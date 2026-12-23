import Canon.Lemmas.CobordismSingularities.Structured.Cone.Product

/-!
# The cone on a link of a framed datum, as a tuple

The half-interval as a cell of the suspended bordisms with free boundary is the cone on its end;
so the map from the framed bordisms to those of the structured datum takes the cone on a link to
the half-interval times that link, moved by its smoothing at the standard frame.

## Main definitions

* `CobordismSingularities.StructuredSingularityDatum.coneMap`: the half-interval times the fibres
  at a simplex of smoothed frames.

## Main results

* `CobordismSingularities.SingularityDatum.exists_forgetSmoothing_eq`: the standard frame has a
  smoothing.
* `CobordismSingularities.SingularityDatum.toStructuredTuple_cone`: the cone is the half-interval
  times the link.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Bundle HigherBord
  HigherCat

namespace CobordismSingularities

/-- Transporting a cell of the bordisms with free boundary along an equality of multi-indices
keeps its strata and the ends of its intervals. -/
theorem halfIntervalEndMod_map_eqToHom {d : ℕ} {K K' : Fin (d + 1) → SimplexCategory} (h : K' = K)
    (f : (((1 : ℕ), op K) : SegalGamma × _) ⟶ ((1 : ℕ), op K'))
    (hf : f = Prod.mkHom (𝟙 _) (eqToHom h).op)
    (c : (halfIntervalEnd d).datum.toShape.Tuple 1 (fun q => (K q).len) 0) :
    let c' : (halfIntervalEnd d).datum.toShape.Tuple 1 (fun q => (K' q).len) 0 :=
      ((Functor.uncurry.obj (halfIntervalEndMod d) ⋙ Mod.forget _).map f).app (op ⦋0⦌) c
    c'.1.2 = c.1.2 ∧ ∀ q (i : Fin ((K' q).len + 1)) (i' : Fin ((K q).len + 1)) (s : ExtSimplex 0),
      (i : ℕ) = i' → (c'.1.1 q).a i s = (c.1.1 q).a i' s ∧
        (c'.1.1 q).b i s = (c.1.1 q).b i' s := by
  intro c'
  subst h
  have e : c' = c := by
    subst hf
    exact congrArg (fun φ => φ.app (op ⦋0⦌) c)
      ((Functor.uncurry.obj (halfIntervalEndMod d) ⋙ Mod.forget _).map_id
        (((1 : ℕ), op K') : SegalGamma × _))
  rw [e]
  refine ⟨rfl, fun q i i' s hi => ?_⟩
  obtain rfl := Fin.ext hi
  exact ⟨rfl, rfl⟩

namespace StructuredSingularityDatum

variable {n k : ℕ} (X : StructuredSingularityDatum n (k + 1))

/-- The cell of the half-interval in the suspended bordisms with free boundary. -/
noncomputable abbrev halfCell :
    ((boundarySuspension k (n - (k + 1)) X.length_eq ⋙ Mod.forget _).obj
      ((1 : ℕ), op (morphismIndex n (k + 1)))) _⦋0⦌ :=
  ((halfIntervalSuspensionCell k (n - (k + 1)) X.length_eq).app
    ((1 : ℕ), op (morphismIndex n (k + 1)))).app (op ⦋0⦌)
      (ULift.up ⟨(𝟙 _, 1), fun h =>
        absurd h (not_mem_outOfUnit_id ⟨k, by have := X.length_le; omega⟩)⟩)

/-- The bordism with free boundary of the cell of the half-interval. -/
noncomputable abbrev halfCellTuple :
    X.LastBdry 1 (morphismIndex n (k + 1)) 0 :=
  X.halfCell.1.2

/-- The bordism with free boundary of the cell of the half-interval is the cone on its end. -/
theorem halfCell_spec :
    X.halfCellTuple.1.2 = (halfIntervalEnd (n - (k + 1))).datum.coneGraphs
        (halfIntervalEnd (n - (k + 1))).singularLabel ∧
      ∀ q (i : Fin ((morphismIndex n (k + 1) (lastDirection X.length_eq q)).len + 1))
        (i' : Fin ((morphismIndex (n - (k + 1) + 1) 1 q).len + 1)) (s : ExtSimplex 0),
        (i : ℕ) = i' →
          (X.halfCellTuple.1.1 q).a i s = (coneIntervals (n - (k + 1) + 1) 0 q).a i' s ∧
            (X.halfCellTuple.1.1 q).b i s = (coneIntervals (n - (k + 1) + 1) 0 q).b i' s := by
  let d := n - (k + 1)
  let A := Functor.uncurry.obj (halfIntervalEndMod d) ⋙ Mod.forget _
  let L' := (lastDirections X.length_eq).obj (morphismIndex n (k + 1))
  let g₀ : (((1 : ℕ), op (morphismIndex (d + 1) 1)) : SegalGamma × _) ⟶ ((1 : ℕ), op L') :=
    Prod.mkHom (𝟙 _) (eqToHom (lastDirections_morphismIndex X.length_eq)).op
  let g₁ : (((1 : ℕ), op L') : SegalGamma × _) ⟶ ((1 : ℕ), op L') :=
    Prod.mkHom (SegalGamma.ofFun (m := 1) fun _ => 1)
      ((lastDirections X.length_eq).map (𝟙 (morphismIndex n (k + 1)))).op
  let c := (halfIntervalEnd d).datum.cone (halfIntervalEnd d).singularLabel
  have hg : g₀ ≫ g₁ =
      Prod.mkHom (𝟙 _) (eqToHom (lastDirections_morphismIndex X.length_eq)).op := by
    refine Prod.ext ?_ ?_
    · show 𝟙 _ ≫ (SegalGamma.ofFun (m := 1) (m' := 1) fun _ => 1) = 𝟙 _
      rw [Category.id_comp]
      refine SegalGamma.hom_ext fun i => ?_
      fin_cases i <;> rfl
    · show _ ≫ ((lastDirections X.length_eq).map (𝟙 _)).op = _
      rw [CategoryTheory.Functor.map_id, op_id, Category.comp_id]
  have he : X.halfCell.1.2 = (A.map (g₀ ≫ g₁)).app (op ⦋0⦌) c := by
    show (A.obj ((1 : ℕ), op L')).map (⦋0⦌.const ⦋0⦌ 0).op
      ((A.map g₁).app _ ((A.map g₀).app _ c)) = _
    rw [show (⦋0⦌.const ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) from congrArg Quiver.Hom.op
      (Subsingleton.elim _ _), Functor.map_id_apply, A.map_comp]
    rfl
  have h := halfIntervalEndMod_map_eqToHom (lastDirections_morphismIndex X.length_eq) (g₀ ≫ g₁)
    hg c
  dsimp only at h
  unfold halfCellTuple
  rw [he]
  exact h

/-- The half-interval times the fibres at a simplex of smoothed frames. -/
noncomputable abbrev coneMap :
    X.smoothFrames ⟶ (X.bord.obj (1 : ℕ)).obj (op (morphismIndex n (k + 1))) :=
  lift (SSet.const X.halfCell) (𝟙 _) ≫ X.productBdry ((1 : ℕ), op (morphismIndex n (k + 1)))

/-- On vertices the half-interval times the fibres is the cone. -/
theorem coneMap_app (s : X.smoothFrames _⦋0⦌) :
    X.coneMap.app (op ⦋0⦌) s = X.cone s := by
  refine congrArg (fun e => (X.productBdry ((1 : ℕ), op (morphismIndex n (k + 1)))).app (op ⦋0⦌)
    (e, s)) ?_
  show ((boundarySuspension k (n - (k + 1)) X.length_eq ⋙ Mod.forget _).obj
    ((1 : ℕ), op (morphismIndex n (k + 1)))).map (⦋0⦌.const ⦋0⦌ 0).op X.halfCell = _
  rw [show (⦋0⦌.const ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) from congrArg Quiver.Hom.op
    (Subsingleton.elim _ _), Functor.map_id_apply]

end StructuredSingularityDatum

namespace SingularityDatum

variable {n k : ℕ} (X : SingularityDatum n (k + 1)) (x : X.Label (Fin.last (k + 1)))

/-- The standard frame with the moved link. -/
noncomputable abbrev linkFrame : X.toStructured.smoothFrames _⦋0⦌ :=
  ⟨(ContinuousMap.const _ (X.labelFrame x), X.linkSmoothing x), X.isSmoothing_linkSmoothing x⟩

/-- The standard frame has a smoothing. -/
theorem exists_forgetSmoothing_eq :
    let standardFrame : (Bundle.orthonormalFrameBundle (n - (k + 1))
        (X.toStructured.bundle (Fin.last (k + 1))).Fiber).TotalSpace :=
      ⟨WithTopology.toTopology ⊥ x, EuclideanSpace.basisFun (Fin (n - (k + 1))) ℝ⟩
    ∃ s, X.toStructured.forgetSmoothing.app (op ⦋0⦌) s =
      ContinuousMap.const (ExtSimplex 0) standardFrame :=
  ⟨X.linkFrame x, rfl⟩

/-- The intervals of a cone are those of the half-interval times the link. -/
theorem coneIntervals_eq_productIntervals :
    coneIntervals n k = productIntervals X.toStructured.length_eq
      (𝟙 (morphismIndex n (k + 1)) ≫ toLooped n k) X.toStructured.halfCellTuple.1.1 := by
  have key : ∀ {a b : SimplexCategory} (p : a = b) (z : Fin (a.len + 1)),
      ((eqToHom p).toOrderHom z : ℕ) = z := by
    rintro a b rfl z
    rfl
  funext i
  rw [Category.id_comp]
  unfold productIntervals
  split_ifs with hi
  · have hj : ∀ j, ((toLooped n k i).toOrderHom j : ℕ) = j := fun j => by
      rw [toLooped, dif_pos hi]
      exact key _ j
    rw [linkIntervalsOver_zero]
    refine IntSimplex.ext (funext fun j => funext fun s => ?_)
      (funext fun j => funext fun s => ?_)
    · exact (intervals_eq_of_ne hi.ne j _ s (hj j).symm).1
    · exact (intervals_eq_of_ne hi.ne j _ s (hj j).symm).2
  · have hlt : (i : ℕ) - k < n - (k + 1) + 1 := by omega
    have hlen : ∀ j : Fin ((morphismIndex n (k + 1) i).len + 1),
        (j : ℕ) < (morphismIndex (n - (k + 1) + 1) 1 ⟨(i : ℕ) - k, hlt⟩).len + 1 := fun j => by
      have e : morphismIndex (n - (k + 1) + 1) 1 ⟨(i : ℕ) - k, hlt⟩ =
          morphismIndex n (k + 1) i := by
        unfold morphismIndex
        exact if_congr (show (i : ℕ) - k < 1 ↔ (i : ℕ) < k + 1 by omega) rfl rfl
      rw [e]
      exact j.isLt
    have hcone : ∀ (j : Fin ((morphismIndex n (k + 1) i).len + 1)) (s : ExtSimplex 0),
        (coneIntervals n k i).a j s =
            (coneIntervals (n - (k + 1) + 1) 0 ⟨(i : ℕ) - k, hlt⟩).a ⟨j, hlen j⟩ s ∧
          (coneIntervals n k i).b j s =
            (coneIntervals (n - (k + 1) + 1) 0 ⟨(i : ℕ) - k, hlt⟩).b ⟨j, hlen j⟩ s := by
      intro j s
      by_cases hik : (i : ℕ) ≤ k
      · simp [coneIntervals, hik, show (i : ℕ) - k = 0 by omega, endIntervals]
      · simp [coneIntervals, hik, show ¬ (i : ℕ) - k = 0 by omega, IntSimplex.unitFamily]
    refine IntSimplex.ext (funext fun j => funext fun s => ?_)
      (funext fun j => funext fun s => ?_)
    · exact (hcone j s).1.trans
        (X.toStructured.halfCell_spec.2 _ _ _ s (key _ j)).1.symm
    · exact (hcone j s).2.trans
        (X.toStructured.halfCell_spec.2 _ _ _ s (key _ j)).2.symm

/-- The cone on a link is the half-interval times the link moved by its smoothing. -/
theorem toStructuredTuple_cone :
    X.toStructuredTuple (X.cone x) = X.toStructured.cone (X.linkFrame x) := by
  have hG := X.toStructured.halfCell_spec.1
  refine StructuredShape.Tuple.ext X.coneIntervals_eq_productIntervals (fun j β => ?_)
    fun i j β => ?_
  · show X.coneGraphs x j β = X.toStructured.productBdryStrata (fun _ => X.labelFrame x)
      (X.linkSmoothing x) (X.toStructured.halfCellTuple.1.2 0)
      (X.toStructured.halfCellTuple.1.2 1) j β
    rw [hG]
    induction j using Fin.lastCases with
    | last =>
      exact (X.productTop_halfCone x β).symm.trans
        (X.toStructured.productBdryStrata_last _ _ _ _ β).symm
    | cast j =>
      exact (X.productStratum_halfCone x β j).symm.trans
        (X.toStructured.productBdryStrata_castSucc _ _ _ _ j β).symm
  · show X.toShape.productWalls (X.coneGraphs x) i j β =
      X.toStructured.productBdryWalls (fun _ => X.labelFrame x) (X.linkSmoothing x)
        (X.toStructured.halfCellTuple.1.2 0) (X.toStructured.halfCellTuple.1.2 1) i j β
    rw [hG]
    induction i using Fin.lastCases with
    | last =>
      simp only [StructuredSingularityDatum.productBdryWalls, Fin.lastCases_last]
      exact (X.productTopWall_halfCone x β j).symm
    | cast i =>
      simp only [StructuredSingularityDatum.productBdryWalls, Fin.lastCases_castSucc]
      exact (X.productWall_halfCone x β i j).symm

end SingularityDatum

end CobordismSingularities
