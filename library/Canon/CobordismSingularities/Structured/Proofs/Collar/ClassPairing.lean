import Canon.CobordismProgram.Noncompact.Proofs.Oriented.FrameParams
import Canon.CobordismSingularities.Proofs.Excision.CollarParts
import Canon.CobordismSingularities.Proofs.Excision.ConfigStrata
import Canon.CobordismSingularities.Proofs.Excision.Slices
import Canon.CobordismSingularities.Structured.Proofs.Collar.ClassMap
import Canon.CobordismSingularities.Structured.Proofs.Collar.FieldPairing

/-!
# Configurations and points as class configurations

A configuration of a shape of length `k + 1` and a family of points of `P` over its simplex give
classes: at a point the class of the value there and of the point at its parameter.  When the
cones of the shape commute with rotations these form a class configuration, so configurations
and simplices of `P` pair into class configurations, and those without wall into such ones.

## Main definitions

* `CobordismSingularities.Collar.classPairMap`: the class of a value and a point, as a map.
* `CobordismSingularities.Collar.classPairing`, `classLowerPairing`: the two pairings.

## Main results

* `CobordismSingularities.Collar.linearIndependent_pointRotate`: rotated frames are frames.
* `CobordismSingularities.Collar.isClassConfig_pairField`: pairs are class configurations.
-/

open CategoryTheory MonoidalCategory Set Canon Canon.Bordism HigherCat
open CobordismLow.Opens (fieldBord value mapValue)
open CobordismSingularities.Excision

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k : ℕ} {X : SingularityShape n (k + 1)}

/-- The first `n - codim` vectors of a rotated frame are independent when those of the frame
are. -/
theorem linearIndependent_pointRotate (g : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)
    (v : ConfigValue X)
    (h : LinearIndependent ℝ fun d : Fin (n - codim v) ↦ v.2 (d.castLE (Nat.sub_le _ _))) :
    LinearIndependent ℝ fun d : Fin (n - codim (pointRotate g v)) ↦
      (pointRotate g v).2 (d.castLE (Nat.sub_le _ _)) := by
  have hle : n - (k + 1) ≤ n - codim v := Nat.sub_le_sub_left (codim_le v) n
  have e : (fun d : Fin (n - codim v) ↦ (pointRotate g v).2 (d.castLE (Nat.sub_le _ _))) =
      frameSMul (blockMatrix hle g)
        fun d : Fin (n - codim v) ↦ v.2 (d.castLE (Nat.sub_le _ _)) := by
    funext d
    rw [pointRotate_snd_apply, frameSMul_blockMatrix]
    rfl
  have h' := CobordismProgram.Oriented.linearIndependent_frameSMul (blockMatrix hle g) h
  rw [← e] at h'
  exact h'

/-- The vectors of a rotated frame lie in every subspace with those of the frame. -/
theorem liftVector_pointRotate_mem (g : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)
    (v : ConfigValue X) {W : Submodule ℝ (Canon.Bordism.Ambient n)}
    (h : ∀ q, liftVector (v.2 q) ∈ W) (d : Fin n) : liftVector ((pointRotate g v).2 d) ∈ W := by
  show liftLinear n ((pointRotate g v).2 d) ∈ W
  rw [pointRotate_snd_apply]
  split_ifs with hd
  · simp only [frameSMul, map_sum, map_smul]
    exact W.sum_mem fun i _ ↦ W.smul_mem _ (h _)
  · exact h d

variable {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q]
  [MulAction (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) P]
  [MulAction (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) Q]

variable (X P) in
/-- The class of a value and a point, as a map. -/
def classPairMap : C((configType X).Value × P, (classType X P).Value) :=
  ⟨fun x ↦ classMk x.1 x.2, continuous_classMk⟩

/-- All classes are admissible. -/
theorem isAdmissible_classPairMap (W : Submodule ℝ (Canon.Bordism.Ambient n))
    (v : (configType X).Value) (u : P) (_ : (configType X).IsAdmissible W v) :
    (classType X P).IsAdmissible W (classPairMap X P (v, u)) :=
  trivial

variable {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}

/-- Over a point, the representatives of the classes of a pair are those of the values there and
the point at their parameter. -/
theorem mem_liftStrata_pairField_iff (u : C(Canon.TopologicalSimplex a.len, P))
    (σ : StructuredFamily (fieldStructure (configType X)) m K a) (β : Fin m)
    (z : Point n a.len × (ConfigValue X × P)) :
    z ∈ liftStrata (pairField (classPairMap X P) isAdmissible_classPairMap u σ) β ↔
      ∃ v, (z.1, v) ∈ strata σ β ∧ classMk v (u z.1.2) = classMk z.2.1 z.2.2 := by
  have hfold : ∀ (y : ℕ → ℝ) {v w : ConfigValue X}, codim v = codim w →
      (foldedCoord y v : ℕ → ℝ) = foldedCoord y w := fun y v w h ↦ by
    unfold foldedCoord
    rw [h]
  constructor
  · rintro ⟨p, hp, hval, he⟩
    have hc : codim (value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩) = codim z.2.1 :=
      codim_eq_of_classMk_eq hval
    refine ⟨value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩, ⟨p, hp, Prod.ext ?_ rfl⟩, ?_⟩
    · exact he.trans (congrArg (fun y ↦ ((y, p.1.2), p.2)) (hfold p.1.1 hc.symm))
    · rw [show z.1.2 = p.2 from (congrArg (fun w : Point n a.len ↦ w.2) he :)]
      exact hval
  · rintro ⟨v, ⟨p, hp, he⟩, hv⟩
    obtain ⟨h₁, rfl⟩ := Prod.ext_iff.1 he
    have hs : z.1.2 = p.2 := (congrArg (fun w : Point n a.len ↦ w.2) h₁ :)
    rw [hs] at hv
    refine ⟨p, hp, hv, h₁.trans ?_⟩
    exact congrArg (fun y ↦ ((y, p.1.2), p.2)) (hfold p.1.1 (codim_eq_of_classMk_eq hv))

variable (hX : IsRotationStable X)

include hX in
/-- **Pairs are class configurations.** -/
theorem isClassConfig_pairField (u : C(Canon.TopologicalSimplex a.len, P))
    {σ : StructuredFamily (fieldStructure (configType X)) m K a} (hσ : IsConfig σ) :
    IsClassConfig (pairField (classPairMap X P) isAdmissible_classPairMap u σ) := by
  intro β
  refine ⟨fun p hp ↦ (hσ β).standIn p hp, fun p hp v u' he y hy hfold ↦ ?_,
    fun p hp ↦ (hσ β).support p hp, fun p hp v u' he hpos ↦ ?_, fun i q₀ hq₀ ↦ ?_⟩
  · have hc : codim (value σ p) = codim v := codim_eq_of_classMk_eq he
    obtain ⟨h, h'⟩ := (hσ β).invariant p hp y (hc ▸ hy) (by
      unfold foldedCoord at hfold ⊢
      rw [hc]
      exact hfold)
    exact ⟨h, congrArg (fun w ↦ classMk w (u p.1.2)) h'⟩
  · have hc : codim (value σ p) = codim v := codim_eq_of_classMk_eq he
    obtain ⟨g, rfl, -⟩ := classMk_eq_classMk_iff.1 (show classMk (value σ p) (u p.1.2) = _ from he)
    obtain ⟨hli, hd⟩ := (hσ β).frame p hp (hc ▸ hpos)
    refine ⟨linearIndependent_pointRotate g _ hli, fun d ↦ ⟨?_, fun hle ↦ ?_⟩⟩
    · exact liftVector_pointRotate_mem g _ (fun q ↦ (hd q).1) d
    · refine ((pointRotate_snd_apply g (value σ p) d).trans (dif_neg fun hlt ↦ ?_)).trans
        ((hd d).2 hle)
      have := codim_le (value σ p)
      have : n - codim (value σ p) ≤ d := hle
      omega
  · obtain ⟨O, hO, hq, r, hr, hiff⟩ := (hσ β).collar i q₀ hq₀
    refine ⟨O, hO, hq, r, hr, fun z hzO hzi hzr ↦ ?_⟩
    obtain ⟨x, v', u'⟩ := z
    rw [mem_liftStrata_pairField_iff]
    constructor
    · rintro ⟨v, hv, he⟩
      obtain ⟨g, hg, hu⟩ := classMk_eq_classMk_iff.1 he
      have hmem : (x, v') ∈ coneSet i (rotateSlice g (strata σ β)) := by
        rw [hX g i]
        exact ⟨(x, v), (hiff (x, v) hzO ((codim_eq_of_classMk_eq he).le.trans hzi) hzr).1 hv,
          Prod.ext rfl hg⟩
      obtain ⟨_, ⟨zS, hS, rfl⟩, y, hy, j, zE, hE, r', hr', h₁, h₂, h₃⟩ := hmem
      refine ⟨(zS.1, pointRotate g zS.2), ?_, y, hy, j, zE, hE, r', hr', h₁, h₂, h₃⟩
      refine (mem_liftStrata_pairField_iff u σ β _).2
        ⟨zS.2, hS, classMk_eq_classMk_iff.2 ⟨g, rfl, ?_⟩⟩
      rw [show zS.1.2 = x.2 from (congrArg (fun w : Point n a.len ↦ w.2) h₁ :).symm]
      exact hu
    · rintro ⟨zS, hS, y, hy, j, zE, hE, r', hr', h₁, h₂, h₃⟩
      obtain ⟨vS, hvS, he⟩ := (mem_liftStrata_pairField_iff u σ β _).1 hS
      obtain ⟨g, hg, hu⟩ := classMk_eq_classMk_iff.1 he
      have hmem : (x, v') ∈ coneSet i (rotateSlice g (strata σ β)) :=
        ⟨zS, ⟨(zS.1, vS), hvS, Prod.ext rfl hg⟩, y, hy, j, zE, hE, r', hr', h₁, h₂, h₃⟩
      rw [hX g i] at hmem
      obtain ⟨⟨x', v⟩, hv, he'⟩ := hmem
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he'
      refine ⟨v, (hiff (x', v) hzO hzi hzr).2 hv, classMk_eq_classMk_iff.2 ⟨g, rfl, ?_⟩⟩
      rw [show x'.2 = zS.1.2 from (congrArg (fun w : Point n a.len ↦ w.2) h₁ :)]
      exact hu

include hX in
/-- Configurations and simplices of points pair into class configurations. -/
theorem classPairing_mem {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    (z : ((fieldBord (configType X)).obj d).obj L) (u : (extComplex P).obj L)
    (hz : (configSub X).Mem z) :
    (classConfigSub X P).Mem
      ((fieldPairing (classPairMap X P) isAdmissible_classPairMap d).app L (z, u)) :=
  isClassConfig_pairField hX (stdRestrict u) hz

include hX in
/-- Configurations without wall and simplices of points pair into such class configurations. -/
theorem classLowerPairing_mem {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    (z : ((fieldBord (configType X)).obj d).obj L) (u : (extComplex P).obj L)
    (hz : (lowerSub (X := X)).Mem z) :
    (classLowerSub X P).Mem
      ((fieldPairing (classPairMap X P) isAdmissible_classPairMap d).app L (z, u)) :=
  ⟨isClassConfig_pairField hX (stdRestrict u) hz.1, hz.2⟩

variable (P) in
/-- **The pairing of configurations and simplices of `P`.** -/
def classPairing (d : Local.Index n) :
    (configSub X).toDiagram.obj d ⊗ extComplex P ⟶ (classConfigSub X P).toDiagram.obj d :=
  subPairing (classPairing_mem hX) d

variable (P) in
/-- The pairing of configurations without wall and simplices of `P`. -/
def classLowerPairing (d : Local.Index n) :
    (lowerSub (X := X)).toDiagram.obj d ⊗ extComplex P ⟶ (classLowerSub X P).toDiagram.obj d :=
  subPairing (classLowerPairing_mem hX) d

/-- The pairing is natural in the indices. -/
theorem classPairing_natural (d d' : Local.Index n) (f : d ⟶ d') :
    (configSub X).toDiagram.map f ▷ _ ≫ classPairing P hX d' =
      classPairing P hX d ≫ (classConfigSub X P).toDiagram.map f :=
  subPairing_natural (classPairing_mem hX) d d' f

/-- The pairing without wall is natural in the indices. -/
theorem classLowerPairing_natural (d d' : Local.Index n) (f : d ⟶ d') :
    (lowerSub (X := X)).toDiagram.map f ▷ _ ≫ classLowerPairing P hX d' =
      classLowerPairing P hX d ≫ (classLowerSub X P).toDiagram.map f :=
  subPairing_natural (classLowerPairing_mem hX) d d' f

end CobordismSingularities.Collar
