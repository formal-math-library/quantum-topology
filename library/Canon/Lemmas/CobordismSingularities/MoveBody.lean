import Canon.CobordismSingularities.ConeModel
import Canon.Lemmas.Bordism.Higher.StrHomeomorph
import Canon.Lemmas.Bordism.Higher.StrSimplex
import Canon.Lemmas.CobordismSingularities.Coordinates
import Canon.Lemmas.CobordismSingularities.Push

/-!
# Moving the body coordinates of structured bordisms

Bordisms embedded in `ℝ^∞ × ℝ^d` with a tangential structure are moved by the injective map of
coordinates `linkBody i`, by which a link of codimension `i + 1` puts its body coordinates.

## Main results

* `CobordismSingularities.tuple_moveBody`: the moved graphs of a tuple form a tuple.
-/

open CategoryTheory Bundle HigherBord

namespace CobordismSingularities

/-- The move of sequences is injective. -/
theorem bodyEmb_injective (i : ℕ) : Function.Injective (bodyEmb i) := fun v w h =>
    funext fun p => by
  have h' := congrFun h (linkBody i p)
  rwa [bodyEmb, bodyEmb, (linkBody_injective i).extend_apply,
    (linkBody_injective i).extend_apply] at h'

variable {r n d l m : ℕ} {K : Fin d → ℕ} {X : Type} {F : Type} {E : X → Type}

variable [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E]

/-- A structured simplex moved by an injective linear map of positions. -/
theorem exists_strSimplex_push {r' : ℕ} (A : (Fin r → ℝ) →L[ℝ] (Fin r' → ℝ))
    (P : (Fin r' → ℝ) →L[ℝ] (Fin r → ℝ)) (hPA : ∀ v, P (A v) = v)
    (σ : StrSimplex F E r n d K l) :
    ∃ τ : StrSimplex F E r' n d K l, τ.I = σ.I ∧
      τ.graphInf = Set.range fun q : verticalBundle σ.M =>
        (((extendZero r' (A q.1.1.1), q.1.1.2), (extendZero r' (A q.1.2.1), q.1.2.2)),
          σ.total q) := by
  have hA : Function.Injective A := fun v w h => by rw [← hPA v, h, hPA]
  obtain ⟨τ, hI, hM, hV⟩ := exists_push A hA σ.toPBordSimplex
  have back : ∀ y ∈ τ.M, ((P y.1, y.2) : Total r d l) ∈ σ.M ∧ A (P y.1) = y.1 := by
    intro y hy
    rw [hM] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    simp only [hPA]
    exact ⟨hx, trivial⟩
  have backV : ∀ y, ∀ hy : y ∈ τ.M, ∀ v ∈ verticalSpace τ.M y,
      ((P v.1, v.2) : (Fin r → ℝ) × (Fin d → ℝ)) ∈ verticalSpace σ.M (P y.1, y.2) ∧
        A (P v.1) = v.1 := by
    intro y hy v hv
    have e : ((A (P y.1), y.2) : Total r' d l) = y := Prod.ext (back y hy).2 rfl
    rw [← e] at hv
    obtain ⟨u, hu, rfl⟩ := (hV _ (back y hy).1 v).1 hv
    simp only [hPA]
    exact ⟨hu, trivial⟩
  let T : ∀ y : τ.M, verticalSpace τ.M y.1 ≃ₗ[ℝ]
      verticalSpace σ.M ((P y.1.1, y.1.2) : Total r d l) := fun y =>
    { toFun := fun v => ⟨(P v.1.1, v.1.2), (backV y.1 y.2 v.1 v.2).1⟩
      map_add' := fun v w => Subtype.ext (Prod.ext (map_add P _ _) rfl)
      map_smul' := fun c v => Subtype.ext (Prod.ext (map_smul P _ _) rfl)
      invFun := fun u => ⟨(A u.1.1, u.1.2), by
        have e : ((A (P y.1.1), y.1.2) : Total r' d l) = y.1 := Prod.ext (back y.1 y.2).2 rfl
        exact (congrArg (fun x => (A u.1.1, u.1.2) ∈ verticalSpace τ.M x) e).mp
          ((hV _ (back y.1 y.2).1 _).2 ⟨u.1, u.2, rfl⟩)⟩
      left_inv := fun v => Subtype.ext (Prod.ext (backV y.1 y.2 v.1 v.2).2 rfl)
      right_inv := fun u => Subtype.ext (Prod.ext (hPA _) rfl) }
  let base : τ.M → X := fun y => σ.base ⟨(P y.1.1, y.1.2), (back y.1 y.2).1⟩
  have hbase : Continuous base := σ.continuous_base.comp (Continuous.subtype_mk
    ((P.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)) _)
  let φ : verticalBundle τ.M → verticalBundle σ.M := fun q =>
    ⟨((P q.1.1.1, q.1.1.2), (P q.1.2.1, q.1.2.2)), (back _ q.2.1).1, (backV _ q.2.1 _ q.2.2).1⟩
  have hφ : Continuous φ := Continuous.subtype_mk
    (((P.continuous.comp (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))).prodMk
      (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))).prodMk
      ((P.continuous.comp (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))).prodMk
        (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))) _
  refine ⟨StrSimplex.ofContinuous τ base hbase
    (fun y => (T y).trans (σ.triv ⟨(P y.1.1, y.1.2), (back y.1 y.2).1⟩))
    (σ.continuous_total.comp hφ), hI, ?_⟩
  ext z
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨φ q, ?_⟩
    refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)) rfl
    · exact congrArg (extendZero r') (back _ q.2.1).2
    · exact congrArg (extendZero r') (backV _ q.2.1 _ q.2.2).2
  · rintro ⟨q, rfl⟩
    have hy : ((A q.1.1.1, q.1.1.2) : Total r' d l) ∈ τ.M := hM ▸ Set.mem_image_of_mem _ q.2.1
    have hv : (((A q.1.2.1, q.1.2.2)) : (Fin r' → ℝ) × (Fin d → ℝ)) ∈
        verticalSpace τ.M ((A q.1.1.1, q.1.1.2) : Total r' d l) :=
      (hV q.1.1 q.2.1 _).2 ⟨q.1.2, q.2.2, rfl⟩
    let q' : verticalBundle τ.M := ⟨((A q.1.1.1, q.1.1.2), (A q.1.2.1, q.1.2.2)), hy, hv⟩
    refine ⟨q', Prod.ext rfl ?_⟩
    show σ.total (φ q') = σ.total q
    refine σ.total_congr ?_
    exact Prod.ext (Prod.ext (hPA _) rfl) (Prod.ext (hPA _) rfl)

/-- The graphs of a tuple with the body coordinates moved form a tuple. -/
theorem tuple_moveBody (i : ℕ) (p : StableStrTuple F E n d m K l) :
    (∃ r : ℕ, ∀ β : Fin m, ∃ σ : StrSimplex F E r n d K l,
        σ.I = p.1.1 ∧ σ.graphInf = moveBody i '' p.1.2 β) ∧
      Pairwise (Function.onFun Disjoint fun β =>
        GraphInf.support F E (moveBody i '' p.1.2 β)) := by
  obtain ⟨⟨r, hr⟩, hdisj⟩ := p.2
  refine ⟨⟨(Finset.range r).sup (linkBody i) + 1, fun β => ?_⟩, fun β β' hne => ?_⟩
  · obtain ⟨σ, hI, hG⟩ := hr β
    let e : Fin r → Fin ((Finset.range r).sup (linkBody i) + 1) := fun q =>
      ⟨linkBody i q, Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_range.2 q.2))⟩
    have he : Function.Injective e := fun q q' h =>
      Fin.ext (linkBody_injective i (congrArg Fin.val h))
    let A : (Fin r → ℝ) →L[ℝ] (Fin ((Finset.range r).sup (linkBody i) + 1) → ℝ) :=
      LinearMap.toContinuousLinearMap (Function.ExtendByZero.linearMap ℝ e)
    let P : (Fin ((Finset.range r).sup (linkBody i) + 1) → ℝ) →L[ℝ] (Fin r → ℝ) :=
      LinearMap.toContinuousLinearMap (LinearMap.funLeft ℝ ℝ e)
    obtain ⟨τ, hτI, hτG⟩ := exists_strSimplex_push A P
      (fun v => funext fun q => he.extend_apply v _ q) σ
    refine ⟨τ, hτI.trans hI, ?_⟩
    have hext : ∀ v : Fin r → ℝ,
        extendZero ((Finset.range r).sup (linkBody i) + 1) (A v) = bodyEmb i (extendZero r v) := by
      intro v
      funext q
      by_cases hq : ∃ q', linkBody i q' = q
      · obtain ⟨q', rfl⟩ := hq
        rw [bodyEmb, (linkBody_injective i).extend_apply]
        by_cases hq' : q' < r
        · rw [extendZero, dif_pos (e ⟨q', hq'⟩).2, extendZero, dif_pos hq']
          exact he.extend_apply v _ ⟨q', hq'⟩
        · rw [extendZero, extendZero, dif_neg hq']
          split
          · exact Function.extend_apply' v
              (0 : Fin ((Finset.range r).sup (linkBody i) + 1) → ℝ) _ fun ⟨a, ha⟩ => hq' <| by
              rw [← linkBody_injective i (congrArg Fin.val ha)]
              exact a.2
          · rfl
      · rw [bodyEmb, Function.extend_apply' _ _ _ hq, extendZero]
        split
        · exact Function.extend_apply' v
              (0 : Fin ((Finset.range r).sup (linkBody i) + 1) → ℝ) _ fun ⟨a, ha⟩ =>
            hq ⟨a, congrArg Fin.val ha⟩
        · rfl
    rw [hτG, ← hG, StrSimplex.graphInf, ← Set.range_comp]
    refine congrArg Set.range (funext fun q => ?_)
    simp only [Function.comp_apply, moveBody, hext]
    rfl
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ ⟨_, ⟨w, hw, rfl⟩, hwz⟩
    have e : w.1.1 = z.1.1 := Prod.ext
      (bodyEmb_injective i (congrArg Prod.fst hwz)) (congrArg Prod.snd hwz :)
    exact Set.disjoint_left.1 (hdisj hne) ⟨z, hz, rfl⟩ ⟨w, hw, e⟩

end CobordismSingularities
