import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Cells
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.PinnedSquares
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.SquareBoundary
import Canon.Lemmas.HigherCat.HoPullbackComplete
import Canon.Lemmas.HigherCat.UnderlyingSegalTwoComplete
import Canon.Other.Proofs.Lemmas.HigherCategory.HomotopyPullback.FibreOverContractible

/-!
# Invertible cells between pinned edges come from paths

In an injectively fibrant complete diagram an invertible cell between two edges of the pinned
space with the same pins of their vertices is the arrow of a path of edges which keeps the
vertices: the rows of the pinned space are complete, and the pins of two vertices form a space
with contractible components, so the path can be moved into one fibre.

## Main results

* `HigherCat.exists_pathArrow_eq`: an arrow of a constant simplicial space is that of a path.
* `CobordismLow.DimensionTwo.DualPart.isCompleteSegalSpace_pinned_row`
* `CobordismLow.DimensionTwo.DualPart.exists_path_in_fibre`
* `CobordismLow.DimensionTwo.DualPart.exists_path_of_isIso_cell`
-/

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.Bridge HomotopicalAlgebra SSet.modelCategoryQuillen

namespace HigherCat

variable {K : SSet.{0}} [SSet.KanComplex K]

omit [SSet.KanComplex K] in
/-- The arrow of a constant path is the identity. -/
theorem pathArrow_const (c : K _⦋0⦌) :
    pathArrow (SSet.const c : Δ[1] ⟶ K) = HoArrow.id c := by
  have e : ∀ i, pathEnd (SSet.const c : Δ[1] ⟶ K) i = c := fun i =>
    (congrArg SSet.yonedaEquiv (SSet.comp_const _ _)).trans (SSet.yonedaEquiv_const _)
  have key : ∀ (x y : K _⦋0⦌) (_ : x = c) (_ : y = c) (h₀ : intervalVertex 0 ≫
        (SSet.const x : Δ[1] ⟶ K) = SSet.const x)
      (h₁ : intervalVertex 1 ≫ (SSet.const x : Δ[1] ⟶ K) = SSet.const x)
      (k₀ : intervalVertex 0 ≫ (SSet.const c : Δ[1] ⟶ K) = SSet.const x)
      (k₁ : intervalVertex 1 ≫ (SSet.const c : Δ[1] ⟶ K) = SSet.const y),
      (⟨x, y, SSet.π₀.mk (SSet.yonedaEquiv (mapSpace.pathPoint (constSimplicialSpace K) x
        (SSet.const x) (SSet.const c) h₀ h₁ k₀ k₁))⟩ : HoArrow (constSimplicialSpace K)) =
          HoArrow.id c := by
    rintro x y rfl rfl h₀ h₁ k₀ k₁
    exact mk_pathPoint_eq_id _ _ _ h₀ h₁
  exact key _ _ (e 0) (e 1) _ _ _ _

/-- The arrow of a point of the space of paths is that of the path. -/
theorem pathSpaceArrow_ofHom (S : Δ[1] ⟶ K) :
    pathSpaceArrow (SSet.yonedaEquiv (pathSpace.ofHom S)) = pathArrow S := by
  let Γ : Δ[1] ⟶ pathSpace K := MonoidalClosed.curry (intervalMin ≫ S)
  let Q := SSet.yonedaEquiv (pathSpace.ofHom S)
  have hΓ₁ : intervalVertex 1 ≫ Γ = pathSpace.ofHom S :=
    pathSpace.vertex_one_comp_curry_intervalMin S
  have hΓev : ∀ i, Γ ≫ pathSpace.ev K i =
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ intervalMin ≫ S :=
    fun i => curry_comp_ev _ i
  have hev₀ : (pathSpace.ev K 0).app (op ⦋0⦌) Q = pathEnd S 0 :=
    (SSet.yonedaEquiv_comp _ _).symm.trans
      (congrArg SSet.yonedaEquiv (pathSpace.ofHom_ev S 0))
  have h₀ : Γ ≫ pathSpace.ev K 0 = SSet.const (pathEnd S 0) := by
    rw [hΓev, reassoc_of% lift_const_zero_id_intervalMin,
      ← SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from Δ[1]) (pathEnd S 0),
      ← eq_const_yonedaEquiv, ← Category.assoc, SSet.comp_const]
  have h₁ : Γ ≫ pathSpace.ev K 1 = S := by
    rw [hΓev, reassoc_of% lift_const_one_id_intervalMin]
  have hsrc : pathEnd Γ 0 = (pathSpace.const K).app (op ⦋0⦌) (pathEnd S 0) :=
    (congrArg SSet.yonedaEquiv (pathSpace.vertex_zero_comp_curry_intervalMin S)).trans
      (SSet.yonedaEquiv_comp _ _)
  have e : pathArrow Γ = (existsUnique_arrow_from_const Q).exists.choose := by
    refine (existsUnique_arrow_from_const Q).unique ⟨?_, ?_, ?_⟩
      (existsUnique_arrow_from_const Q).exists.choose_spec
    · rw [hev₀]
      exact hsrc
    · exact congrArg SSet.yonedaEquiv hΓ₁
    · rw [pathArrow_map, h₀, pathArrow_const, hev₀]
  rw [pathSpaceArrow, ← e, pathArrow_map, h₁]

/-- An arrow of a constant simplicial space is the arrow of a path. -/
theorem exists_pathArrow_eq (t : HoArrow (constSimplicialSpace K)) :
    ∃ R : Δ[1] ⟶ K, intervalVertex 0 ≫ R = SSet.const t.src ∧
      intervalVertex 1 ≫ R = SSet.const t.tgt ∧ pathArrow R = t := by
  let hK : IsSegalSpace (constSimplicialSpace K) := isSegalSpace_const _
  have := kanComplex_pathSpace K
  let hP : IsSegalSpace (constSimplicialSpace (pathSpace K)) := isSegalSpace_const _
  obtain ⟨s, hs⟩ := HoPoint.exists_arrow_eq (hZ := hK) t (p := ⟨t.src⟩) (q := ⟨t.tgt⟩) rfl rfl
  obtain ⟨c, p, q, P, Q, hP₀, hP₁, hQ₀, hQ₁, hp, hq, hpq⟩ := HoPoint.exists_pathArrow_comp s
  have := fibration_lift_pathSpace_ev K
  have := fibration_fst K K
  have : Fibration (pathSpace.ev K 0) := by
    rw [← lift_fst (pathSpace.ev K 0) (pathSpace.ev K 1)]
    infer_instance
  have htriv : (MorphismProperty.monomorphisms SSet.{0}).rlp (pathSpace.ev K 0) :=
    ((Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_pathSpace_ev K 0)).rlp_of_fibration
  -- a family of paths with constant starts from the first path to the second
  have hv : ∀ i, intervalVertex i ≫ (SSet.const c.point : Δ[1] ⟶ K) = SSet.const c.point :=
    fun i => SSet.comp_const _ _
  obtain ⟨Γ, hΓ₀, hΓ₁, hΓ⟩ := CobordismLow.DimensionTwo.DualPart.exists_path_of_rlp htriv
    (pathSpace.ofHom P) (pathSpace.ofHom Q) (SSet.const c.point)
    (by rw [SSet.stdSimplex.δ_one_eq_const, pathSpace.ofHom_ev, hP₀]; exact hv 0)
    (by rw [SSet.stdSimplex.δ_zero_eq_const, pathSpace.ofHom_ev, hQ₀]; exact hv 1)
  rw [SSet.stdSimplex.δ_one_eq_const] at hΓ₀
  rw [SSet.stdSimplex.δ_zero_eq_const] at hΓ₁
  have hR₀ : intervalVertex 0 ≫ Γ ≫ pathSpace.ev K 1 = SSet.const t.src := by
    rw [← Category.assoc, hΓ₀, pathSpace.ofHom_ev, hP₁]
  have hR₁ : intervalVertex 1 ≫ Γ ≫ pathSpace.ev K 1 = SSet.const t.tgt := by
    rw [← Category.assoc, hΓ₁, pathSpace.ofHom_ev, hQ₁]
  refine ⟨Γ ≫ pathSpace.ev K 1, hR₀, hR₁, ?_⟩
  obtain ⟨w, hw⟩ := HoPoint.exists_arrow_eq (hZ := hP) (pathArrow Γ)
    (p := ⟨pathEnd Γ 0⟩) (q := ⟨pathEnd Γ 1⟩) rfl rfl
  have hends : ∀ (i : Fin 2) (S : Δ[1] ⟶ K), intervalVertex i ≫ Γ = pathSpace.ofHom S →
      pathSpaceArrow (pathEnd Γ i) = pathArrow S := fun i S h => by
    rw [show pathEnd Γ i = SSet.yonedaEquiv (pathSpace.ofHom S) from congrArg SSet.yonedaEquiv h]
    exact pathSpaceArrow_ofHom S
  obtain ⟨a, ha⟩ := HoPoint.exists_arrow_eq (hZ := hK) (pathSpaceArrow (pathEnd Γ 0))
    (p := (HoPoint.map (constSpaceMap (pathSpace.ev K 0))).obj (⟨pathEnd Γ 0⟩ : HoPoint hP))
    (q := (HoPoint.map (constSpaceMap (pathSpace.ev K 1))).obj (⟨pathEnd Γ 0⟩ : HoPoint hP))
    (src_pathSpaceArrow _) (tgt_pathSpaceArrow _)
  obtain ⟨b, hb⟩ := HoPoint.exists_arrow_eq (hZ := hK) (pathSpaceArrow (pathEnd Γ 1))
    (p := (HoPoint.map (constSpaceMap (pathSpace.ev K 0))).obj (⟨pathEnd Γ 1⟩ : HoPoint hP))
    (q := (HoPoint.map (constSpaceMap (pathSpace.ev K 1))).obj (⟨pathEnd Γ 1⟩ : HoPoint hP))
    (src_pathSpaceArrow _) (tgt_pathSpaceArrow _)
  have hnat := HoPoint.pathSpaceArrow_natural w a ha b hb
  obtain ⟨r, hr⟩ := HoPoint.exists_arrow_eq (hZ := hK) (pathArrow (Γ ≫ pathSpace.ev K 1))
    (p := ⟨t.src⟩) (q := ⟨t.tgt⟩)
    ((congrArg SSet.yonedaEquiv hR₀).trans (SSet.yonedaEquiv_const _))
    ((congrArg SSet.yonedaEquiv hR₁).trans (SSet.yonedaEquiv_const _))
  have h₁ := HoPoint.isComposite_arrow a
    ((HoPoint.map (hZ' := hK) (constSpaceMap (pathSpace.ev K 1))).map w)
  rw [hnat] at h₁
  have h₂ := HoPoint.isComposite_arrow
    ((HoPoint.map (hZ' := hK) (constSpaceMap (pathSpace.ev K 0))).map w) b
  rw [ha, hends 0 P hΓ₀, HoPoint.arrow_map, hw, pathArrow_map, ← hp, ← hr] at h₁
  rw [hb, hends 1 Q hΓ₁, HoPoint.arrow_map, hw, pathArrow_map, hΓ, pathArrow_const,
    ← HoPoint.arrow_id, ← hq] at h₂
  have h₃ := HoPoint.isComposite_arrow (𝟙 c) q
  rw [Category.id_comp] at h₃
  rw [HoArrow.IsComposite.unique hK h₂ h₃, HoPoint.isComposite_arrow_iff, ← hpq] at h₁
  have := HoPoint.isIso_constSpace p
  rw [← hr, (cancel_epi p).1 h₁, hs]

end HigherCat

namespace CobordismLow.DimensionTwo.DualPart

/-- A map from a Kan complex to a discrete simplicial set is a Kan fibration. -/
theorem fibration_to_discrete {E : SSet.{0}} [SSet.KanComplex E] {S : Type}
    (p : E ⟶ discrete.obj S) : Fibration p := by
  rw [HomotopicalAlgebra.fibration_iff, fibrations_eq]
  intro _ _ _ hi
  simp only [J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨i⟩⟩ := hi
  refine ⟨fun {t g} sq ↦ ?_⟩
  have := discrete_kanComplex S
  have : HasLiftingProperty (SSet.horn.{0} (n + 1) i).ι (Limits.terminal.from E) :=
    SSet.anodyneExtensions.horn_ι i _
      ((HomotopicalAlgebra.fibration_iff _).1 (inferInstanceAs (Fibration _)))
  have sq' : CommSq t (SSet.horn.{0} (n + 1) i).ι (Limits.terminal.from E)
      (Limits.terminal.from _) := ⟨Limits.terminal.hom_ext _ _⟩
  refine ⟨⟨{ l := sq'.lift, fac_left := sq'.fac_left, fac_right := ?_ }⟩⟩
  exact discrete_hom_ext_horn i
    (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ p) sq'.fac_left)).trans sq.w)

/-- Paths in a discrete simplicial set are constant. -/
theorem eq_const_of_discrete {S : Type} (f : (Δ[1] : SSet.{0}) ⟶ discrete.obj S) :
    f = SSet.const (pathEnd f 0) := by
  refine SSet.yonedaEquiv.injective ?_
  refine Eq.trans (discrete_app_map f (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
      (SSet.stdSimplex.objEquiv.symm (𝟙 _))).symm ?_
  exact congrArg (f.app (op ⦋0⦌)) (SSet.stdSimplex.obj₀Equiv.injective rfl)

variable {Y : SimplicialObject (SimplicialObject SSet.{0})}

/-- The rows of the pinned space are complete when those of the given space are. -/
theorem isCompleteSegalSpace_pinned_row (hc : ∀ a, IsCompleteSegalSpace (Y.obj a))
    (a : SimplexCategoryᵒᵖ) : IsCompleteSegalSpace ((pinned Y).obj a) :=
  isCompleteSegalSpace_hoPullbackFunctor _ _ (hc a)
    (isCompleteSegalSpace_comp_vertexPower_obj (hc _) a)
    (isCompleteSegalSpace_comp_vertexPower_obj
      ((isCompleteSegalSpace_const_iff _).2 (discrete_kanComplex (levelPoint Y 0))) a)

/-- A path between two points of one fibre of a fibration over a base with contractible
components has the arrow of a path in the fibre. -/
theorem exists_path_in_fibre {E B : SSet.{0}} [SSet.KanComplex B] (q : E ⟶ B) [Fibration q]
    {S : Type} (m : B ⟶ discrete.obj S) (hm : HigherCat.IsWeakEquivalence m) (b : B _⦋0⦌)
    (R₀ : Δ[1] ⟶ E) (h₀ : intervalVertex 0 ≫ R₀ ≫ q = SSet.const b)
    (h₁ : intervalVertex 1 ≫ R₀ ≫ q = SSet.const b) :
    ∃ R : Δ[1] ⟶ E, R ≫ q = SSet.const b ∧ pathArrow R = pathArrow R₀ := by
  have := discrete_kanComplex S
  have : Fibration m := fibration_to_discrete m
  -- the component of the base
  let d : (Δ[0] : SSet.{0}) ⟶ discrete.obj S := SSet.const (m.app (op ⦋0⦌) b)
  let B' := pullback m d
  let pB : B' ⟶ B := pullback.fst m d
  have := Canon.fibration_pullback_snd m d
  have := Canon.kanComplex_point
  have : SSet.KanComplex B' := isFibrant_of_fibration (pullback.snd m d)
  have hB' : Canon.IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from B') := by
    rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (SSet.stdSimplex.isTerminalObj₀.from B')
      (pullback.snd m d)]
    exact .of_rlp (MorphismProperty.pullback_snd _ _
      ((Bridge.isWeakEquivalence_iff _).2 hm).rlp_of_fibration)
  -- the total space over it and the fibre
  let E' := pullback q pB
  let π : E' ⟶ E := pullback.fst q pB
  let q' : E' ⟶ B' := pullback.snd q pB
  have : Fibration q' := Canon.fibration_pullback_snd q pB
  have : SSet.KanComplex E' := isFibrant_of_fibration q'
  let c : (Δ[0] : SSet.{0}) ⟶ B' := pullback.lift (SSet.const b) (𝟙 _) (by simp [d])
  obtain ⟨b', hb'⟩ : ∃ b', c = SSet.const b' := ⟨_, eq_const_yonedaEquiv _⟩
  let F := pullback q' (SSet.const b' : Δ[0] ⟶ B')
  let i : F ⟶ E' := pullback.fst _ _
  have := Canon.fibration_pullback_snd q' (SSet.const b' : Δ[0] ⟶ B')
  have : SSet.KanComplex F :=
    isFibrant_of_fibration (pullback.snd q' (SSet.const b' : Δ[0] ⟶ B'))
  have hi : Canon.IsWeakEquivalence i := by
    refine Canon.isWeakEquivalence_of_isPullback_const (x := b') hB' (i := i) (p := q') ?_
    rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (SSet.stdSimplex.isTerminalObj₀.from F)
      (pullback.snd q' (SSet.const b'))]
    exact IsPullback.of_hasPullback _ _
  have hbB : (SSet.const b' : Δ[0] ⟶ B') ≫ pB = SSet.const b := by
    rw [← hb']
    exact pullback.lift_fst _ _ _
  -- the path in the component
  let R₂ : Δ[1] ⟶ B' := pullback.lift (R₀ ≫ q) (SSet.stdSimplex.isTerminalObj₀.from _) (by
    rw [eq_const_of_discrete ((R₀ ≫ q) ≫ m), SSet.comp_const]
    refine congrArg SSet.const ?_
    rw [pathEnd, ← Category.assoc, h₀, SSet.const_comp, SSet.yonedaEquiv_const])
  let R₁ : Δ[1] ⟶ E' := pullback.lift R₀ R₂ (pullback.lift_fst _ _ _).symm
  have hend : ∀ j : Fin 2, intervalVertex j ≫ R₁ ≫ q' = SSet.const b' := fun j => by
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    simp only [R₁, R₂, q', pB, Category.assoc, pullback.lift_snd_assoc, pullback.lift_fst]
    rw [← hb', pullback.lift_fst]
    fin_cases j
    exacts [h₀, h₁]
  let z (j : Fin 2) : F _⦋0⦌ := SSet.yonedaEquiv
    (pullback.lift (intervalVertex j ≫ R₁) (𝟙 _) (by rw [Category.assoc, hend, Category.id_comp]))
  have hz : ∀ j, i.app (op ⦋0⦌) (z j) = pathEnd R₁ j := fun j =>
    (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv (pullback.lift_fst _ _ _))
  obtain ⟨w, hw⟩ := HoPoint.exists_arrow_eq (hZ := isSegalSpace_const E') (pathArrow R₁)
    (p := ⟨i.app (op ⦋0⦌) (z 0)⟩) (q := ⟨i.app (op ⦋0⦌) (z 1)⟩) (hz 0).symm (hz 1).symm
  obtain ⟨v, hv⟩ := (mapSpace.bijective_mapπ₀_map (constSpaceMap i) (fun _ => ‹SSet.KanComplex F›)
    (fun _ => ‹SSet.KanComplex E'›) (fun _ => (Bridge.isWeakEquivalence_iff i).1 hi)
    (z 0) (z 1)).2 w
  obtain ⟨R, -, -, hR⟩ := exists_pathArrow_eq (K := F) ⟨z 0, z 1, v⟩
  have hRi : pathArrow (R ≫ i) = pathArrow R₁ := by
    rw [← pathArrow_map, hR, ← hw]
    exact congrArg (fun c => (⟨i.app (op ⦋0⦌) (z 0), i.app (op ⦋0⦌) (z 1), c⟩ :
      HoArrow (constSimplicialSpace E'))) hv
  refine ⟨(R ≫ i) ≫ π, ?_, ?_⟩
  · have e : i ≫ π ≫ q = pullback.snd q' (SSet.const b') ≫ SSet.const b := by
      rw [show π ≫ q = q' ≫ pB from pullback.condition, ← Category.assoc,
        show i ≫ q' = _ ≫ SSet.const b' from pullback.condition, Category.assoc, hbB]
    rw [Category.assoc, Category.assoc, e, ← Category.assoc, SSet.comp_const]
  · rw [← pathArrow_map π, hRi, pathArrow_map]
    exact congrArg pathArrow (pullback.lift_fst _ _ _)

variable {Z : Local.Diagram 2}

/-- **Paths of pinned edges.**  An invertible cell between edges with the same vertices is the
arrow of a path with constant vertices. -/
theorem exists_path_of_isIso_cell (hF : Canon.IsInjectivelyFibrant Z)
    (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
    {g g' : levelPoint (pinned (diagramCells Z)) 1}
    (hv : ∀ i : Fin 2, Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) g =
      Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) g')
    (θ : (isPinned_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ))).Cell g g') [IsIso θ] :
    ∃ R : (Δ[1] : SSet.{0}) ⟶ (pinned (diagramCells Z) _⦋1⦌) _⦋0⦌,
      intervalVertex 0 ≫ R = SSet.const g ∧ intervalVertex 1 ≫ R = SSet.const g' ∧
      (∀ i : Fin 2, R ≫ Bridge.vertexApp (pinned (diagramCells Z)) (op ⦋1⦌) (op ⦋0⦌) i =
        SSet.const (Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) g)) ∧
      HoPoint.arrow θ = (pathArrow R).map (constMap (pinned (diagramCells Z) _⦋1⦌)) := by
  let Y := diagramCells Z
  have hrows := isSegalSpace_cells_row hZ (1 : ℕ)
  have := (isSegalSpace_pinned_row (Y := Y) hrows (op ⦋1⦌)).kanComplex_obj (op ⦋0⦌)
  have := (isSegalSpace_pinned_row (Y := Y) hrows (op ⦋0⦌)).kanComplex_obj (op ⦋0⦌)
  obtain ⟨u, hs, ht, hu⟩ := isPath_of_isIso
    (isCompleteSegalSpace_pinned_row (Y := Y) (isCompleteSegalSpace_cells_row hZ (1 : ℕ))
      (op ⦋1⦌)) θ
  obtain ⟨R₀, hR₀, hR₁, hR⟩ := exists_pathArrow_eq u
  rw [hs] at hR₀
  rw [ht] at hR₁
  -- the ends of the edges lie over discrete marks
  let q := squareColumns (pinned Y) (op ⦋0⦌)
  have := fibration_squareColumns_objects hF
  have : Fibration q := fibration_of_isPullback (isPullback_pinned_columns (op ⦋0⦌))
  let S := levelPoint Y 0
  let P := (pinned Y _⦋0⦌) _⦋0⦌
  let σ : P ⟶ discrete.obj S := (pinnedMark Y).app (op ⦋0⦌)
  have : SSet.KanComplex ((discreteSpace S).obj (op ⦋0⦌)) := discrete_kanComplex _
  have := discrete_kanComplex S
  have := kanComplex_tensor P P
  let m : P ⊗ P ⟶ discrete.obj (S × S) :=
    (σ ⊗ₘ σ) ≫ { app := fun _ => ↾fun x => (x.1, x.2) }
  have hm : HigherCat.IsWeakEquivalence m := by
    refine (isWeakEquivalence_tensorHom_of_kanComplex (isWeakEquivalence_pinnedMark hrows _)
      (isWeakEquivalence_pinnedMark hrows _)).comp (@isWeakEquivalence_of_isIso _ _ _ ?_)
    exact ⟨{ app := fun _ => ↾fun x => (x.1, x.2) }, rfl, rfl⟩
  have hends : ∀ e : levelPoint (pinned Y) 1, (∀ v, levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) g =
      levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) e) →
      q.app (op ⦋0⦌) e = q.app (op ⦋0⦌) g :=
    fun e he => Prod.ext (he 0).symm (he 1).symm
  obtain ⟨R, hRq, hRa⟩ := exists_path_in_fibre q m hm (q.app (op ⦋0⦌) g) R₀
    (by rw [← Category.assoc, hR₀, SSet.const_comp])
    (by rw [← Category.assoc, hR₁, SSet.const_comp]; exact congrArg SSet.const (hends g' hv))
  have hA : pathArrow R = u := hRa.trans hR
  have he : ∀ j, intervalVertex j ≫ R = SSet.const (pathEnd R j) := fun j => eq_const_yonedaEquiv _
  refine ⟨R, (he 0).trans (congrArg SSet.const ?_), (he 1).trans (congrArg SSet.const ?_),
    fun v => ?_, by rw [hA]; exact hu.symm⟩
  · exact (congrArg (fun w => w.src) hA).trans hs
  · exact (congrArg (fun w => w.tgt) hA).trans ht
  · have h := hRq =≫ fst _ _
    have h' := hRq =≫ snd _ _
    simp only [q, Category.assoc, lift_fst, lift_snd, SSet.const_comp] at h h'
    fin_cases v
    exacts [h, h']

/-- A path of triangles is the arrow of a cell, whose faces are the arrows of the paths of its
edges. -/
theorem exists_cell_of_trianglePath {W : SimplicialObject (SimplicialObject SSet.{0})}
    (hW : IsPinned W) {L L' : levelPoint W 2} {Γ : (Δ[1] : SSet.{0}) ⟶ (W _⦋2⦌) _⦋0⦌}
    (h₀ : intervalVertex 0 ≫ Γ = SSet.const L) (h₁ : intervalVertex 1 ≫ Γ = SSet.const L') :
    ∃ T : hW.Cell (triangleOf W L 0 1 2) (triangleOf W L' 0 1 2),
      ∀ (θ : ⦋1⦌ ⟶ ⦋2⦌) {e₁ e₂ : levelPoint W 1}
        (he₁ : Bridge.levelMap θ (triangleOf W L 0 1 2) = e₁)
        (he₂ : Bridge.levelMap θ (triangleOf W L' 0 1 2) = e₂),
        HoPoint.arrow (hW.face θ he₁ he₂ T) =
          (pathArrow (Γ ≫ (W.map θ.op).app (op ⦋0⦌))).map (constMap (W _⦋1⦌)) := by
  obtain ⟨T, hT⟩ := HoPoint.exists_arrow_eq (hZ := hW.segal 2)
    ((pathArrow Γ).map (constMap (W _⦋2⦌))) (p := ⟨triangleOf W L 0 1 2⟩)
    (q := ⟨triangleOf W L' 0 1 2⟩)
    (((constMap_app_zero_apply _ _).trans ((congrArg SSet.yonedaEquiv h₀).trans
      (SSet.yonedaEquiv_const _))).trans (triangleOf_self L).symm)
    (((constMap_app_zero_apply _ _).trans ((congrArg SSet.yonedaEquiv h₁).trans
      (SSet.yonedaEquiv_const _))).trans (triangleOf_self L').symm)
  refine ⟨T, fun θ _ _ he₁ he₂ => ?_⟩
  rw [IsPinned.arrow_face, hT, HoArrow.map_map, ← pathArrow_map, HoArrow.map_map]
  exact congrArg (pathArrow Γ).map (constMap_naturality (W.map θ.op)).symm

end CobordismLow.DimensionTwo.DualPart
