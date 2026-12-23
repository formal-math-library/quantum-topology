import Canon.CobordismSingularities.Proofs.Structured.Assembly.CollarStrata
import Canon.CobordismSingularities.Structured.Proofs.Collar.CollarLifts
import Canon.CobordismSingularities.Structured.Proofs.Collar.UnlinkedSquare

/-!
# The configuration under the lift out of all orbits

Under the lift of a configuration of the point and a simplex of frames with walls lies a
configuration over the same intervals, with the strata that the pair of the two gives when the
walls are identified by those along the frames.  On the side of the linked frames this is the
collar family of the pair.  On the other side the links are empty and the walls too: only the
moved wall remains, which is what keeping the top stratum and compressing gives.

## Main results

* `CobordismSingularities.Collar.IsFrameWalls.eq_empty_of_not_isLinked`: no walls over empty links.
* `CobordismSingularities.Collar.strata_compress_wallClasses`: the strata over empty links.
* `CobordismSingularities.Collar.strata_forgetCollar_collarLift`: the strata under the lift.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat HigherBord
open CobordismLow
open CobordismLow.Opens (value mapValue)
open CobordismSingularities.Excision (coordPart fold)
open CobordismSingularities.Structured.Excision (ConfigShape Walls Rep collarType forgetCollar
  mkValue mkValue_eq_iff)
open scoped unitInterval

noncomputable section

namespace CobordismSingularities.Collar

variable {n k : ℕ} {X : ConfigShape n (k + 1)}

/-- **Over empty links there are no walls.** -/
theorem IsFrameWalls.eq_empty_of_not_isLinked {T : Type} [TopologicalSpace T]
    {u : C(T, X.Frame (Fin.last k).succ)} {w : T → Walls n} (hw : IsFrameWalls u w) (t : T)
    (ht : ¬ IsLinked X (u t)) : w t = fun _ ↦ ∅ := by
  funext j
  refine eq_empty_of_forall_notMem fun x hx ↦ ?_
  rcases lt_or_ge (Fin.last k : ℕ) j with hj | hj
  · exact ((hw.walls t).empty j hj).subset hx
  · obtain ⟨r, h, -⟩ :=
      ((hw.walls t).domain ⟨j, Nat.lt_succ_of_le hj⟩ x.1.1 x.1.2).1 ⟨x.2, hx⟩
    exact ht ⟨_, _, h⟩

variable {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}
  (hfree : ∀ (g : Matrix.orthogonalGroup (Fin (n - (Fin.last k).succ)) ℝ)
    (f : X.Frame (Fin.last k).succ), g • f = f → g = 1)
  {u : C(Canon.TopologicalSimplex a.len, X.Frame (Fin.last k).succ)}
  {w : Canon.TopologicalSimplex a.len → Walls n}
  {σ₀ : StructuredFamily (fieldStructure (Excision.configType (pointShape n k))) m K a}

include hfree in
/-- **The strata over empty links.**  Keeping the top stratum, pairing with the frames and
compressing gives the strata of the pair, as the walls and the products are empty. -/
theorem strata_compress_wallClasses (hk : k < n) (hσ : Excision.IsConfig σ₀)
    (hw : IsFrameWalls u w) (hu : ∀ t, ¬ IsLinked X (u t)) (β : Fin m) :
    Structured.Excision.strata (forgetCollar (compressCollar (ContinuousMap.const _ (1 : I))
      (mapValue (collarOfWall X) (pairField (classPairMap (unlinkedShape (pointShape n k))
        (X.Frame (Fin.last k).succ)) isAdmissible_classPairMap u
          ((configTopColouring (pointShape n k)).relabel σ₀
            (Coproduct.Colouring.keepLabel (1 : Fin 2) m) (fun _ ↦ OrderHom.id) (𝟙 a)))
        fun _ ↦ ⟨trivial, trivial⟩))) β =
      identifiedStrata (pairField (classPairMap (pointShape n k) (X.Frame (Fin.last k).succ))
        isAdmissible_classPairMap u σ₀) (frameIdentification u w) β := by
  classical
  rw [forgetCollar_compressCollar, strata_compressConfig]
  let τ := (configTopColouring (pointShape n k)).relabel σ₀
    (Coproduct.Colouring.keepLabel (1 : Fin 2) m) (fun _ ↦ OrderHom.id) (𝟙 a)
  have hmove : ∀ (p : Point n a.len) (hp : p ∈ σ₀.family.part β),
      k < Excision.codim (value σ₀ ⟨p, σ₀.family.mem_total_of_mem_part hp⟩) →
      compressEntry (X := X) (ContinuousMap.const _ (1 : I))
          (Structured.Excision.foldedPoint p (mkValue (Fin.last k).succ (wallRep
            (value σ₀ ⟨p, σ₀.family.mem_total_of_mem_part hp⟩).2 (u p.2)))) =
        ((((collarMove k (Excision.foldedCoord p.1.1
            (value σ₀ ⟨p, σ₀.family.mem_total_of_mem_part hp⟩))), p.1.2), p.2),
          mkValue (Fin.last k).succ (wallRep (moveFrame k
            (value σ₀ ⟨p, σ₀.family.mem_total_of_mem_part hp⟩).2) (u p.2))) := by
    intro p hp hc
    let v := value σ₀ ⟨p, σ₀.family.mem_total_of_mem_part hp⟩
    have htop : Excision.codim v = k + 1 := le_antisymm (Excision.codim_le_succ v) hc
    obtain ⟨hpos, hvec⟩ := (hσ β).strata_support (htop.trans_le hk) ⟨p, hp, rfl⟩
    change ∀ q ∉ stratumCoords (k + 1) (Excision.codim v), Excision.foldedCoord p.1.1 v q = 0
      at hpos
    change ∀ d, (∀ q ∉ stratumCoords (k + 1) (Excision.codim v), (v.2 d).1 q = 0) ∧ _ at hvec
    rw [htop] at hpos hvec
    have hf : Structured.Excision.foldedCoord p.1.1
        (mkValue (Fin.last k).succ (wallRep v.2 (u p.2))) = Excision.foldedCoord p.1.1 v := by
      show fold (k + 1 - ((Fin.last k).succ : ℕ)) (coordPart n p.1.1) =
        fold (k + 1 - Excision.codim v) (coordPart n p.1.1)
      rw [htop, Fin.val_succ, Fin.val_last]
    refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) rfl) ?_
    · show Excision.doubleTop k 1 (Structured.Excision.foldedCoord p.1.1
        (mkValue (Fin.last k).succ (wallRep v.2 (u p.2)))) = _
      rw [hf]
      exact doubleTop_one_eq_collarMove hpos
    · refine congrArg (mkValue _) (Rep.ext rfl (funext fun d ↦ ?_) rfl)
      exact Prod.ext (doubleTop_one_eq_collarMove (hvec d).1) rfl
  have hwalls : ∀ t (g : Matrix.orthogonalGroup (Fin (n - (Fin.last k).succ)) ℝ),
      orbitWalls u w t (g • u t) = fun _ ↦ ∅ := fun t g ↦ by
    rw [orbitWalls_eq hfree rfl, hw.eq_empty_of_not_isLinked t (hu t)]
    rfl
  ext z
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    obtain ⟨h, hc⟩ := (mem_part_keepTop σ₀ β p).1 hp
    have e : value τ ⟨p, τ.family.mem_total_of_mem_part hp⟩ =
        value σ₀ ⟨p, σ₀.family.mem_total_of_mem_part h⟩ := value_keepTop σ₀ _ _
    let v := value σ₀ ⟨p, σ₀.family.mem_total_of_mem_part h⟩
    refine Or.inl ?_
    have hS : (((Excision.foldedCoord p.1.1 v, p.1.2), p.2), (v, u p.2)) ∈
        liftStrata (pairField (classPairMap (pointShape n k) (X.Frame (Fin.last k).succ))
          isAdmissible_classPairMap u σ₀) β :=
      (mem_liftStrata_pairField_iff u σ₀ β _).2 ⟨v, ⟨p, h, rfl⟩, rfl⟩
    refine ⟨_, mem_identifiedReps_of_mem_liftStrata hS
      (le_antisymm (Excision.codim_le_succ v) hc), ?_⟩
    have hval : value (mapValue (collarOfWall X) (pairField (classPairMap (unlinkedShape
        (pointShape n k)) (X.Frame (Fin.last k).succ)) isAdmissible_classPairMap u τ)
          fun _ ↦ ⟨trivial, trivial⟩) ⟨p, τ.family.mem_total_of_mem_part hp⟩ =
        (mkValue (Fin.last k).succ (wallRep v.2 (u p.2)), ⟨none⟩) :=
      congrArg (fun v' : Excision.ConfigValue (unlinkedShape (pointShape n k)) ↦
        collarOfWall X (classMk v' (u p.2))) e
    have hz := hmove p h hc
    refine ⟨?_, ?_⟩
    · exact (congrArg (fun y ↦ (compressEntry (ContinuousMap.const _ (1 : I))
        (Structured.Excision.foldedPoint p (Prod.fst y))).1) hval).trans
          (congrArg Prod.fst hz)
    · refine ((congrArg (fun y ↦ (compressEntry (ContinuousMap.const _ (1 : I))
        (Structured.Excision.foldedPoint p (Prod.fst y))).2) hval).trans
          (congrArg Prod.snd hz)).trans ?_
      refine congrArg (mkValue _) (Rep.ext rfl rfl ?_)
      exact ((congrArg (orbitWalls u w p.2) (one_smul _ (u p.2)).symm).trans (hwalls p.2 1)).symm
  · rintro (⟨y, hy, h₁, h₂⟩ | hz)
    · obtain ⟨zS, hS, hc, hy₁, hy₂⟩ := exists_lift_of_mem_identifiedReps hy
      obtain ⟨v, ⟨p, hp, he⟩, hcl⟩ := (mem_liftStrata_pairField_iff u σ₀ β zS).1 hS
      obtain ⟨g, hg, hgu⟩ := classMk_eq_classMk_iff.1 hcl
      have hv : v = value σ₀ ⟨p, σ₀.family.mem_total_of_mem_part hp⟩ := congrArg Prod.snd he
      subst hv
      have hp₁ : zS.1 = ((Excision.foldedCoord p.1.1
          (value σ₀ ⟨p, σ₀.family.mem_total_of_mem_part hp⟩), p.1.2), p.2) := congrArg Prod.fst he
      have hk' : k < Excision.codim (value σ₀ ⟨p, σ₀.family.mem_total_of_mem_part hp⟩) := by
        rw [codim_eq_of_classMk_eq hcl, hc]
        exact Nat.lt_succ_self k
      have hpτ := (mem_part_keepTop σ₀ β p).2 ⟨hp, hk'⟩
      refine ⟨_, ⟨p, hpτ, rfl⟩, ?_⟩
      have e : value τ ⟨p, τ.family.mem_total_of_mem_part hpτ⟩ =
          value σ₀ ⟨p, σ₀.family.mem_total_of_mem_part hp⟩ := value_keepTop σ₀ _ _
      refine ((congrArg (fun v' : Excision.ConfigValue (unlinkedShape (pointShape n k)) ↦
        compressEntry (ContinuousMap.const _ (1 : I)) (Structured.Excision.foldedPoint p
          (collarOfWall X (classMk v' (u p.2))).1)) e).trans (hmove p hp hk')).trans ?_
      refine Prod.ext ?_ ?_
      · rw [h₁, hy₁, hp₁]
      · rw [h₂, hy₂, ← hg, ← hgu]
        refine mkValue_eq_iff.2 ⟨g⁻¹, ?_⟩
        refine inv_smul_eq_iff.2 (Rep.ext
          (by rw [hp₁]; rfl)
          (moveFrame_pointRotate g (value σ₀ ⟨p, σ₀.family.mem_total_of_mem_part hp⟩)) ?_)
        refine (hwalls zS.1.2 g).trans ?_
        exact (funext fun j ↦ eq_empty_of_forall_notMem fun _ h ↦ h).symm
    · obtain ⟨y, hy, j, e, r, hr, -⟩ := hz
      obtain ⟨zS, hS, -, -, hy₂⟩ := exists_lift_of_mem_identifiedReps hy
      obtain ⟨v, -, hcl⟩ := (mem_liftStrata_pairField_iff u σ₀ β zS).1 hS
      obtain ⟨g, -, hgu⟩ := classMk_eq_classMk_iff.1 hcl
      rw [hy₂] at hr
      refine absurd ?_ ((isLinked_smul_iff X g (u zS.1.2)).not.2 (hu zS.1.2))
      rw [hgu]
      exact ⟨j, _, hr⟩

section Lift

variable [ContinuousSMul (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)
    (X.Frame (Fin.last k).succ)]
  [T2Space (X.Frame (Fin.last k).succ)]
  {B : Type} [TopologicalSpace B] (π : C(X.Frame (Fin.last k).succ, B)) {B₁ : Set B}
  (hπ : ∀ (g : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) u, π (g • u) = π u)
  {S : SSet.{0}} [ModObj (extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)) S]
  (v : S ⟶ extComplex (X.Frame (Fin.last k).succ))
  [IsModHom (extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)) v]
  (hB : IsClopen B₁)
  {W : ∀ c : SimplexCategoryᵒᵖ, S.obj c → Canon.TopologicalSimplex c.unop.len → Walls n}
  (hk : k < n) (hex : HasRecordedFamilies X) (hW : IsSimplexWalls v W)
  (hB₁ : ∀ f, IsLinked X f ↔ π f ∈ B₁)

/-- **The configuration under the lift out of all orbits**: the intervals of the configuration of
the point and the strata of the pair with the walls along the frames. -/
theorem strata_forgetCollar_collarLift (d : Local.Index n) (c : SimplexCategoryᵒᵖ)
    (x : ((Excision.configSub (pointShape n k)).toDiagram.obj d).obj c) (s : S.obj c) :
    let τ : StructuredFamily (fieldStructure (collarType X)) _ _ c.unop :=
      (((collarLift π hπ v hB hfree hk hex hW hB₁
        (unlinkedLift hk π v hB hπ fun f ↦ (hB₁ f).1)).app d).app c (Quot.mk _ (x, s))).1
    let ρ : StructuredFamily
        (fieldStructure (Excision.configType (pointShape n k))) _ _ c.unop := x.1
    (forgetCollar τ).family.intervals = ρ.family.intervals ∧
      ∀ β, Structured.Excision.strata (forgetCollar τ) β =
        identifiedStrata (pairField (classPairMap (pointShape n k) (X.Frame (Fin.last k).succ))
          isAdmissible_classPairMap (stdRestrict (v.app c s)) ρ)
          (frameIdentification (stdRestrict (v.app c s)) (W c s)) β := by
  let _ := configModObj (isRotationStable_pointShape hk) (n := n)
  have := configIsModHom (isRotationStable_pointShape hk) (n := n)
  obtain ⟨⟨b, s'⟩, rfl⟩ : ∃ z : Σ b, (sideSimplices π v hB b : SSet.{0}).obj c, z.2.1 = s :=
    (basePart_bijective (v ≫ extSing.map π) (sideIndex B₁ hB) c).2 s
  cases b
  · have e := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (sideIncl_collarLift_false π hπ v hB hfree hk hex hW hB₁
        (unlinkedLift hk π v hB hπ fun f ↦ (hB₁ f).1)) d) c) (Quot.mk _ (x, s'))
    intro τ ρ
    have hτ : τ = compressCollar (ContinuousMap.const _ (1 : I))
        (mapValue (collarOfWall X) (pairField (classPairMap (unlinkedShape (pointShape n k))
          (X.Frame (Fin.last k).succ)) isAdmissible_classPairMap (stdRestrict (v.app c s'.1))
            ((configTopColouring (pointShape n k)).relabel ρ
              (Coproduct.Colouring.keepLabel (1 : Fin 2) d.1) (fun _ ↦ OrderHom.id) (𝟙 c.unop)))
          fun _ ↦ ⟨trivial, trivial⟩) := congrArg Subtype.val e
    rw [hτ]
    refine ⟨IntervalGrid.reindex_id _, strata_compress_wallClasses hfree hk x.2
      (hW.walls c s'.1) fun t ht ↦ ?_⟩
    exact Bool.false_ne_true
      ((mem_clopenSide_of_mem_sideSimplices π v hB s'.2 (stdToExt t)).1 ((hB₁ _).1 ht))
  · have e := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (sideIncl_collarLift_true π hπ v hB hfree hk hex hW hB₁
        (unlinkedLift hk π v hB hπ fun f ↦ (hB₁ f).1)) d) c) (Quot.mk _ (x, s'))
    intro τ ρ
    have hτ : τ = (((linkedLift π hπ v hB hfree hk hex hW hB₁).app d).app c
        (Quot.mk _ (x, s'))).1 := congrArg Subtype.val e
    have h := isFrameCollar_linkedLift π hπ v hB hfree hk hex hW hB₁ d c x s'
    rw [← hτ] at h
    exact ⟨h.shadow.intervals_eq, Structured.strata_forgetCollar h.shadow h.recorded h.collar⟩

end Lift

end CobordismSingularities.Collar
