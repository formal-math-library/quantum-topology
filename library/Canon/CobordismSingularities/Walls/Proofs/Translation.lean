import Canon.CobordismSingularities.NaturalHomotopy
import Canon.CobordismSingularities.Walls.Proofs.Defs

/-!
# Translations of a side as shears

A bordism on one side of a wall has constant first coordinate `a`, so a translation of its body
along another coordinate `c` is the shear `v ↦ v + t (v 0) δ_c`, a linear motion that keeps the
first coordinate.  At the times of weights the shears are a natural homotopy of the bordisms with
a domain wall from the identity to the full shear.

## Main definitions

* `CobordismSingularities.Walls.shearSeq c t`: the shear.
* `CobordismSingularities.Walls.shearPairing n d hc M K`: the homotopy.
* `CobordismSingularities.Walls.shearWall n d hc`: its end, a map of `Γ`-objects.

## Main results

* `CobordismSingularities.Walls.areNaturallyHomotopic_comp_shearWall`: a map followed by the
  shear is naturally homotopic to the map.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Bundle Set
  Function HigherCat HigherBord CobordismProgram CobordismProgram.Fold
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Walls

open Test

variable {n d l l' m : ℕ} {k : Fin d → ℕ}

/-- The shear along the coordinate `c`: `t` times the first entry is added to the entry `c`. -/
def shearSeq (c : ℕ) (t : ℝ) (v : ℕ → ℝ) (i : ℕ) : ℝ := if i = c then v i + t * v 0 else v i

/-- The shear keeps the first entry. -/
theorem shearSeq_apply_zero {c : ℕ} (hc : c ≠ 0) (t : ℝ) (v : ℕ → ℝ) :
    shearSeq c t v 0 = v 0 :=
  if_neg hc.symm

/-- The shear by zero is the identity. -/
theorem shearSeq_zero (c : ℕ) (v : ℕ → ℝ) : shearSeq c 0 v = v := by
  funext i
  by_cases hi : i = c <;> simp [shearSeq, hi]

/-- The shears at the times of weights form a motion. -/
theorem isSeqMotion_shearSeq {c : ℕ} (hc : c ≠ 0) (w : Fin (l + 1) → ℝ) :
    IsSeqMotion (l := l) fun s => shearSeq c (Retract.weightTime w s.1) := fun r => by
  let A₀ : ℝ → (Fin r → ℝ) →L[ℝ] Fin (r + c + 1) → ℝ := fun t => LinearMap.toContinuousLinearMap
    { toFun := fun v i => shearSeq c t (extendZero r v) i
      map_add' := fun v v' => by
        funext i
        by_cases h : (i : ℕ) = c <;> by_cases h₁ : (i : ℕ) < r <;> by_cases h₂ : 0 < r <;>
          simp [shearSeq, extendZero, h, h₁, h₂] <;> split_ifs <;> ring
      map_smul' := fun b v => by
        funext i
        by_cases h : (i : ℕ) = c <;> by_cases h₁ : (i : ℕ) < r <;> by_cases h₂ : 0 < r <;>
          simp [shearSeq, extendZero, h, h₁, h₂] <;> split_ifs <;> ring }
  have hA₀ : ContDiff ℝ ∞ A₀ := contDiff_clm_apply_iff.2 fun v => contDiff_pi.2 fun i => by
    by_cases h : (i : ℕ) = c
    · simpa [A₀, shearSeq, h] using (contDiff_const.add (contDiff_id.mul contDiff_const))
    · simpa [A₀, shearSeq, h] using contDiff_const
  have hext : ∀ (t : ℝ) (v : Fin r → ℝ),
      shearSeq c t (extendZero r v) = extendZero (r + c + 1) (A₀ t v) := fun t v => by
    funext i
    by_cases hi : i < r + c + 1
    · simp [extendZero, hi, A₀]
    · have h1 : ¬ i < r := by omega
      have h2 : i ≠ c := by omega
      simp [shearSeq, extendZero, hi, h1, h2]
  have hinj : ∀ t, Injective (A₀ t) := fun t v v' h => extendZero_injective r (funext fun i => by
    have h' := congrArg (extendZero (r + c + 1)) h
    rw [← hext, ← hext] at h'
    have h0 : extendZero r v 0 = extendZero r v' 0 := by
      simpa [shearSeq, hc.symm] using congrFun h' 0
    have hi := congrFun h' i
    by_cases hic : i = c
    · simpa [shearSeq, hic, h0] using hi
    · simpa [shearSeq, hic] using hi)
  obtain ⟨B, hB⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hA₀.continuous.continuousOn
  exact ⟨r + c + 1, A₀ ∘ Retract.weightTime w, B, hA₀.comp (Retract.contDiff_weightTime w),
    fun _ => hinj _, fun s => hB _ (Retract.weightTime_mem_Icc w s), fun s v => hext _ v⟩

/-- A tuple with a domain wall sheared at the times of weights. -/
def shearTuple {c : ℕ} (hc : c ≠ 0) (w : Fin (l + 1) → ℝ) (p : StableWallTuple n d m k l) :
    StableWallTuple n d m k l :=
  motionWall (isSeqMotion_shearSeq hc w) (fun _ => shearSeq_apply_zero hc _) p

/-- The shear commutes with the maps of extended simplices. -/
theorem shearTuple_spatial {c : ℕ} (hc : c ≠ 0) (f : Fin (l' + 1) → Fin (l + 1))
    (w : Fin (l + 1) → ℝ) (p : StableWallTuple n d m k l) :
    shearTuple hc (w ∘ f) (p.spatial f) = (shearTuple hc w p).spatial f := by
  refine Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun β => ?_)))
  have ht : ∀ s : ExtSimplex l', Retract.weightTime (w ∘ f) s.1 =
      Retract.weightTime w (ExtSimplex.map f s).1 := fun s => by
    rw [Retract.weightTime_eq_stepTime, Retract.weightTime_eq_stepTime, ExtSimplex.stepTime_map]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨GraphInf.map f y, hy, ?_⟩
    simp [seqMove, GraphInf.map, TotalInf.map, ht]
  · rintro ⟨y, hy, hyx⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj (congrArg (fun z : FrGraph n d l => z.1.1) hyx :)
    obtain ⟨h3, h4⟩ := Prod.mk.inj (congrArg (fun z : FrGraph n d l => z.1.2) hyx :)
    refine ⟨(((y.1.1.1, x.1.1.2), y.1.2), y.2), ?_, ?_⟩
    · show (((y.1.1.1, _), y.1.2), y.2) ∈ p.1.1.2 β
      rw [show (x.1.1.2.1, ExtSimplex.map f x.1.1.2.2) = y.1.1.2 from h2.symm]
      exact hy
    · rw [h2] at h1 h3
      refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ h4))
        (congrArg Prod.snd hyx :)
      · show shearSeq c (Retract.weightTime (w ∘ f) x.1.1.2.2.1) y.1.1.1 = _
        rw [ht]
        exact h1
      · show shearSeq c (Retract.weightTime (w ∘ f) x.1.1.2.2.1) y.1.2.1 = _
        rw [ht]
        exact h3

/-- The shear commutes with selecting intervals. -/
theorem shearTuple_reindex {c : ℕ} (hc : c ≠ 0) {k' : Fin d → ℕ} (w : Fin (l + 1) → ℝ)
    (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1)) (p : StableWallTuple n d m k l) :
    shearTuple hc w (p.reindex g) = (shearTuple hc w p).reindex g :=
  Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun β =>
    Set.image_inter_preimage (seqMove fun s => shearSeq c (Retract.weightTime w s.1)) (p.1.1.2 β)
      {z : FrGraph n d l | z.1.1.2 ∈ boxFamily fun i => (p.1.1.1 i).reindex (g i)})))

/-- The shear commutes with pointed maps. -/
theorem shearTuple_gamma {c m' : ℕ} (hc : c ≠ 0) (w : Fin (l + 1) → ℝ)
    (f : Fin (m + 1) → Fin (m' + 1)) (p : StableWallTuple n d m k l) :
    shearTuple hc w (p.gamma f) = (shearTuple hc w p).gamma f :=
  Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun _ => Set.image_iUnion₂ _ _)))

variable (n d) {c : ℕ} (hc : c ≠ 0)

/-- The homotopy from the identity to the shear, as a pairing with the interval. -/
def shearPairing (M : SegalGamma) (K : (Fin d → SimplexCategory)ᵒᵖ) :
    ((PBordFrWallGamma n d).obj M).obj K ⊗ (Δ[1] : SSet.{0}) ⟶
      ((PBordFrWallGamma n d).obj M).obj K where
  app L := TypeCat.ofHom fun p => shearTuple hc (Retract.interWeight p.2) p.1
  naturality L L' f := by
    ext p : 3
    exact shearTuple_spatial hc f.unop.toOrderHom (Retract.interWeight p.2) p.1

/-- The full shear, as a map of `Γ`-objects. -/
def shearWall : PBordFrWallGamma n d ⟶ PBordFrWallGamma n d where
  app M :=
    { app := fun K => SSet.ι₁ ≫ shearPairing n d hc M K
      naturality := fun K K' g => by
        ext L p : 4
        exact shearTuple_reindex hc _ (fun i => (g.unop i).toOrderHom) p }
  naturality M M' f := by
    ext K L p : 6
    exact shearTuple_gamma hc _ f.hom.toFun p

/-- The full shear of a tuple is the shear at time `1`. -/
theorem shearWall_apply {M : SegalGamma} {K : (Fin d → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} (p : (((PBordFrWallGamma n d).obj M).obj K).obj L) (β : Fin M) :
    ((((shearWall n d hc).app M).app K).app L p).1.1.2 β =
      seqMove (fun _ => shearSeq c 1) '' p.1.1.2 β := by
  have hw : Retract.interWeight (SSet.ι₁.app L p).2 = fun _ => 1 := funext fun _ => Nat.cast_one
  show seqMove (fun s => shearSeq c (Retract.weightTime
    (Retract.interWeight (SSet.ι₁.app L p).2) s.1)) '' _ = _
  rw [hw]
  refine congrArg (fun f => seqMove f '' p.1.1.2 β) (funext fun s => ?_)
  rw [Retract.weightTime_eq_stepTime, ExtSimplex.stepTime_one]

/-- **A map followed by the shear is naturally homotopic to the map.** -/
theorem areNaturallyHomotopic_comp_shearWall
    {A : SegalGamma ⥤ (Fin d → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} (j : A ⟶ PBordFrWallGamma n d) :
    AreNaturallyHomotopic (Functor.uncurry.map j)
      (Functor.uncurry.map (j ≫ shearWall n d hc)) := by
  refine Relation.EqvGen.rel _ _ ⟨fun a => {
    h := (j.app a.1).app a.2 ▷ Δ[1] ≫ shearPairing n d hc a.1 a.2
    h₀ := ?_
    h₁ := rfl
    rel := by
      ext _ ⟨⟨_, hx⟩, _⟩
      simp at hx }, fun a a' e => ?_⟩
  · ext L p
    show shearTuple hc
      (Retract.interWeight (SSet.ι₀.app L ((((j.app a.1).app a.2).app L) p)).2) _ = _
    rw [show Retract.interWeight (SSet.ι₀.app L ((((j.app a.1).app a.2).app L) p)).2 = fun _ => 0
      from funext fun _ => Nat.cast_zero]
    refine Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun β => ?_)))
    refine (Set.image_congr fun z _ => ?_).trans (Set.image_id _)
    simp [seqMove, Retract.weightTime_eq_stepTime, ExtSimplex.stepTime_zero, shearSeq_zero]
  · ext L p
    show shearTuple hc _ (((Functor.uncurry.map j).app a').app L
        (((Functor.uncurry.obj A).map e).app L p.1)) = _
    rw [show ((Functor.uncurry.map j).app a').app L (((Functor.uncurry.obj A).map e).app L p.1) =
        ((Functor.uncurry.obj (PBordFrWallGamma n d)).map e).app L
          (((Functor.uncurry.map j).app a).app L p.1) from
      ConcreteCategory.congr_hom (congr_app ((Functor.uncurry.map j).naturality e) L) p.1]
    exact (shearTuple_reindex hc _ (fun i => (e.2.unop i).toOrderHom) _).trans
      (congrArg _ (shearTuple_gamma hc _ e.1.hom.toFun _))

end CobordismSingularities.Walls
