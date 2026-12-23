import Canon.CobordismGeneral.Generation.Proofs.Models.PairClasses
import Canon.CobordismGeneral.Values.Proofs.Classes.CubeBoxes
import Canon.CobordismGeneral.Values.Proofs.Forced.BirthSubmersion
import Canon.CobordismGeneral.Values.Proofs.Forced.IdleEdge
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.IdleFaces

/-!
# The configurations of the steps by pairs are members of births

Read in the last two directions, a configuration of the standard cubic has regular boxes without
critical points, its long box is joined through a birth to one without critical points, and on the
bottom and the top the cubic misses the box, so that they are idle.

## Main results

* `CobordismGeneral.Values.lastFace_toLastTwo_cubeAll`: members keep their last part.
* `CobordismGeneral.Values.isBirthMember_pairFamilies`: the conditions of a member of a birth.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (part corep Sub)
open CobordismLow.Local.DiagonalCylinder (start)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Sites (pairProfile pairGrid neg_two_lt_pairProfile pairProfile_lt_two
  singReading iteratedDeriv_pairProfile)
open CobordismGeneral.Generation

noncomputable section

namespace CobordismGeneral.Values

/-- Read in the last two directions, a face of the cube times a part keeps its last part. -/
theorem lastFace_toLastTwo_cubeAll {t : LowerSet (Local.Face 1 Local.pairIndex)} (j : ℕ)
    {d : Local.Index 2} {l : SimplexCategoryᵒᵖ} (z : ((part t).toDiagram.obj d).obj l) :
    lastFace j (Local.face (((toLastTwo j (cubeAll t j)).app d).app l z).1) = Local.face z.1 := by
  induction j with
  | zero => rfl
  | succ j ih => exact ih

/-- A face with last part below a box lies below the cube times the box. -/
theorem le_embFace_cubeBox {r l j : ℕ} {p : Fin 2 → SimplexCategory}
    (v : ∀ i, Fin 2 ↪o Fin ((p i).len + 1)) (e : Fin l ↪ Fin r)
    {G : Local.Face r (prefixIndex j p)}
    (h : lastFace j G ≤ Local.embFace (q := Local.unitIndex) v e (Local.topFace l _)) :
    G ≤ Local.embFace (q := cubeIndex (j + 2)) (cubeBox j v) e (Local.topFace l _) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    refine Prod.le_def.2 ⟨fun i ↦ ?_, (ih (G := (fun i ↦ G.1 i.succ, G.2)) h).2⟩
    induction i using Fin.cases with
    | zero => exact fun x _ ↦ Finset.mem_map.2 ⟨x, Finset.mem_univ _, rfl⟩
    | succ i => exact (ih (G := (fun i ↦ G.1 i.succ, G.2)) h).1 i

variable {j k : ℕ} {hk : k + 1 ≤ j + 2} {c : Local.Index (j + 2)}

/-- **Over the bottom and the top of the outer boxes the axis misses the box.** -/
theorem pairProfile_notMem_of_idle {P : Type} [TopologicalSpace P]
    (z : Local.Index.mk 1 (cubePairIndex j) ⟶ c)
    (h : ((∀ u ∈ (lastFace j (Local.face z)).1 0, (1 : Fin 4) ≤ u) ∧
        ∀ a ∈ (lastFace j (Local.face z)).1 1, a = (0 : Fin 3)) ∨
      (∀ u ∈ (lastFace j (Local.face z)).1 0, u ≤ (2 : Fin 4)) ∧
        ∀ a ∈ (lastFace j (Local.face z)).1 1, a = (2 : Fin 3))
    {s : P} {X : ℝ}
    (hX : X ∈ Ioo ((faceGrid (pairCubeGrid P j) z).lo (Fin.last j).castSucc 0 s)
      ((faceGrid (pairCubeGrid P j) z).hi (Fin.last j).castSucc (Fin.last _) s)) :
    pairProfile 0 X ∉ Ioo ((faceGrid (pairCubeGrid P j) z).lo (Fin.last (j + 1)) 0 s)
      ((faceGrid (pairCubeGrid P j) z).hi (Fin.last (j + 1)) (Fin.last _) s) := fun hμ ↦ by
  have hmem : ∀ i x, Local.vertexMap z i x ∈ (Local.face z).1 i := fun i x ↦
    Finset.mem_image_of_mem _ (Finset.mem_univ x)
  obtain ⟨φ₀, h₀, g₀⟩ := exists_lastVertices (l := 1) (pairGrid P) j (Fin.last j).castSucc 0 rfl
  obtain ⟨φ₁, h₁, g₁⟩ := exists_lastVertices (l := 1) (pairGrid P) j (Fin.last (j + 1)) 1 rfl
  simp only [MovingGrid.reindex, pairCubeGrid, (h₀ _).1, (h₀ _).2, (h₁ _).1, (h₁ _).2] at hX hμ
  have a₀ := g₀ _ _ (hmem (Fin.last j).castSucc 0)
  have a₁ := g₀ _ _ (hmem (Fin.last j).castSucc (Fin.last _))
  have b₀ := g₁ _ _ (hmem (Fin.last (j + 1)) 0)
  have b₁ := g₁ _ _ (hmem (Fin.last (j + 1)) (Fin.last _))
  generalize φ₀ (Local.vertexMap z (Fin.last j).castSucc 0) = u at hX a₀
  generalize φ₀ (Local.vertexMap z (Fin.last j).castSucc (Fin.last _)) = v at hX a₁
  generalize φ₁ (Local.vertexMap z (Fin.last (j + 1)) 0) = a at hμ b₀
  generalize φ₁ (Local.vertexMap z (Fin.last (j + 1)) (Fin.last _)) = b at hμ b₁
  change X ∈ Ioo ((![-4, -5 / 8, -1 / 32, 3] : Fin 4 → ℝ) u)
    ((![-3, -3 / 8, -1 / 64, 4] : Fin 4 → ℝ) v) at hX
  change pairProfile 0 X ∈ Ioo ((![-3, 1 / 16, 2] : Fin 3 → ℝ) a)
    ((![-2, 1 / 8, 3] : Fin 3 → ℝ) b) at hμ
  rcases h with ⟨hu, hb⟩ | ⟨hu, hb⟩
  · have hu₀ := hu u a₀
    obtain rfl := hb b b₁
    have : -5 / 8 ≤ X := by fin_cases u <;> simp at hu₀ hX <;> linarith [hX.1]
    have := neg_two_lt_pairProfile this
    simp at hμ
    linarith [hμ.2]
  · have hv₀ := hu v a₁
    obtain rfl := hb a b₀
    have : X ≤ -1 / 64 := by fin_cases v <;> simp at hv₀ hX <;> linarith [hX.2]
    have := pairProfile_lt_two this
    simp at hμ
    linarith [hμ.1]

/-- **The idle faces of the configuration have no turns of the time before the last.** -/
theorem surjectsOntoTimesFrom_pairFamilies
    (x : ((part (cubeRegion j)).toDiagram.obj c) _⦋0⦌)
    (t : (framingSimplices (k + 1) (j + 2)) _⦋0⦌)
    (h : ((∀ u ∈ (lastFace j (Local.face x.1)).1 0, (1 : Fin 4) ≤ u) ∧
        ∀ a ∈ (lastFace j (Local.face x.1)).1 1, a = (0 : Fin 3)) ∨
      (∀ u ∈ (lastFace j (Local.face x.1)).1 0, u ≤ (2 : Fin 4)) ∧
        ∀ a ∈ (lastFace j (Local.face x.1)).1 1, a = (2 : Fin 3)) :
    ∀ p ∈ (((pairFamilies j k hk).app c).app (op ⦋0⦌) (x, t) :
        StructuredFamily (fieldStructure (labelType (j + 2))) _ _ _).family.total,
      SurjectsOntoTimesFrom (verticalTangent (((pairFamilies j k hk).app c).app (op ⦋0⦌) (x, t) :
        StructuredFamily (fieldStructure (labelType (j + 2))) _ _ _).family.total p)
        (Fin.last j).castSucc :=
  surjectsOntoTimesFrom_of_axis_missed
    ((isBirthModel_pairFamilies j k x).isProfileModel_standardFrame (pairFraming j k) k.succ_pos hk)
    (isBirthModel_pairFamilies j k x).smooth k.succ_pos
    (framingLabel (pairFraming j k)).continuous.continuousOn ((singReading _).read t)
    fun _ _ _ hX ↦ pairProfile_notMem_of_idle x.1 h hX

/-- **The long boxes are joined through births to boxes without critical points.** -/
theorem exists_π₀_mk_pairFamilies_long {m : ℕ} (hm : k + 2 ≤ m)
    (g : Local.Index.mk 1 (cubeIndex (j + 2)) ⟶ c)
    (t : (framingSimplices (k + 1) (j + 2)) _⦋0⦌)
    (y : ((filtration (j + 1) m).toDiagram.obj c) _⦋0⦌)
    (hy : y.1 = ((pairFamilies j k hk).app c).app (op ⦋0⦌)
      (((longRegion j).app c).app (op ⦋0⦌) g, t)) :
    ∃ z : ((filtration (j + 1) 0).toDiagram.obj c) _⦋0⦌, SSet.π₀.mk y =
      SSet.π₀.mk (((Sub.homOfLE (monotone_filtration m.zero_le)).app c).app (op ⦋0⦌) z) := by
  let X := corep (Local.Index.mk 1 (cubeIndex (j + 2))) ⋙
    tensorRight (framingSimplices (k + 1) (j + 2))
  let G : X ⋙ tensorRight Δ[1] ⟶ (filtration (j + 1) m).toDiagram :=
    Sub.lift (bendFamilies j k hk) _ fun z ↦ monotone_filtration hm _
      (((isBirthModel_longCubeGrid (k + 1) z.1.1).isProfileModel_standardFrame
        (cylinderFraming (pairFraming j k)) k.succ_pos hk).hasCriticalPointsIn_isInFiltration_succ
          _ (isBirthModel_longCubeGrid (k + 1) z.1.1).smooth
            (((singReading _).read z.1.2).prodMk (edgeParam z.2)) fun s X _ _ _ _ ↦
              lt_of_lt_of_eq three_pos (iteratedDeriv_pairProfile _ X).2.2.symm)
  let q : (X.obj c) _⦋0⦌ := (g, t)
  have e : SSet.π₀.mk (((SSet.ι₀ : X.obj c ⟶ _) ≫ G.app c).app (op ⦋0⦌) q) =
      SSet.π₀.mk (((SSet.ι₁ : X.obj c ⟶ _) ≫ G.app c).app (op ⦋0⦌) q) :=
    (Canon.IsHomotopic.of_homotopy (G.app c) rfl rfl).π₀_mk_eq q
  refine ⟨⟨_, ((isBirthModel_longCubeGrid (k + 1) g).isProfileModel_standardFrame
      (cylinderFraming (pairFraming j k)) k.succ_pos hk).hasCriticalPointsIn_of_forall_deriv_ne _
        (isBirthModel_longCubeGrid (k + 1) g).smooth
        (((singReading _).read t).prodMk
          (edgeParam ((SSet.ι₁ : X.obj c ⟶ _).app (op ⦋0⦌) q).2)) fun s X _ _ ↦ ?_⟩,
    Eq.trans (congrArg SSet.π₀.mk (Subtype.ext (hy.trans ?_))) e⟩
  · exact (congrArg (fun u : ℝ ↦ deriv (pairProfile u) X) (edgeParam_ι₁ q s)).trans_ne
      (deriv_pairProfile_one_ne_zero X)
  · have h₁ : ((start X ≫ bendFamilies j k hk).app c).app (op ⦋0⦌) q =
        ((Functor.whiskerRight (longRegion j) (tensorRight _) ≫ pairFamilies j k hk).app c).app
          (op ⦋0⦌) q := by rw [start_bendFamilies]
    rw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app,
      ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h₁
    exact h₁.symm

variable {m : ℕ}

/-- **The configurations are members of births**, read in the last two directions. -/
theorem isBirthMember_pairFamilies (hm : k + 2 ≤ m)
    (t : (framingSimplices (k + 1) (j + 2)) _⦋0⦌)
    (v : (part (cubeRegion j)).toDiagram ⟶ (filtration (j + 1) m).toDiagram)
    (hv : v ≫ (filtration (j + 1) m).ι =
      Local.insertParam (part (cubeRegion j)).toDiagram t ≫ pairFamilies j k hk) :
    IsBirthMember (toLastTwo j (cubeAll Local.pairRegion j ≫ v))
      (Functor.whiskerLeft (lastTwo j) (Sub.homOfLE (monotone_filtration m.zero_le))) := by
  have hval : ∀ {c : Local.Index (j + 2)} (x : ((part (cubeRegion j)).toDiagram.obj c) _⦋0⦌),
      ((v.app c).app (op ⦋0⦌) x).1 = ((pairFamilies j k hk).app c).app (op ⦋0⦌) (x, t) :=
    fun {c} x ↦ by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hv c) (op ⦋0⦌)) x
      refine h.trans ?_
      change ((pairFamilies j k hk).app c).app (op ⦋0⦌)
        (x, (framingSimplices (k + 1) (j + 2)).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op t) = _
      rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id,
        CategoryTheory.Functor.map_id]
      rfl
  have hface := fun {a b : ℕ} (α : ⦋a⦌ ⟶ ⦋3⦌) (β : ⦋b⦌ ⟶ ⦋2⦌) hf ↦
    lastFace_toLastTwo_cubeAll (t := Local.pairRegion) j (d := Local.Index.mk 1 (cellIndex a b))
      (l := op ⦋0⦌) ⟨pairFace α β, hf⟩
  obtain ⟨⟨gl, hl⟩, gr, hr⟩ := Local.exists_pairFace_regularBoxes
  have hregular : ∀ {α : ⦋1⦌ ⟶ ⦋3⦌} {β : ⦋1⦌ ⟶ ⦋2⦌} (hf) ,
      (Local.face (pairFace α β) ≤ Local.embFace (q := Local.unitIndex)
          (Local.boxVertices 0 1 (by decide) 0 1 (by decide)) (Function.Embedding.refl (Fin 1))
          (Local.topFace 1 Local.unitIndex) ∨
        Local.face (pairFace α β) ≤ Local.embFace (q := Local.unitIndex)
          (Local.boxVertices 2 3 (by decide) 1 2 (by decide)) (Function.Embedding.refl (Fin 1))
          (Local.topFace 1 Local.unitIndex)) →
      ∃ z, SSet.π₀.mk (((toLastTwo j (cubeAll Local.pairRegion j ≫ v)).app
          (Local.Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌) ⟨pairFace α β, hf⟩) =
        SSet.π₀.mk (((Functor.whiskerLeft (lastTwo j) (Sub.homOfLE (monotone_filtration
          m.zero_le))).app (Local.Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌) z) := fun hf h ↦
    ⟨⟨_, pairFamilies_mem_filtration_zero_of_regularBox j k hk (_, t)
        (h.imp (hface _ _ hf).le.trans (hface _ _ hf).le.trans)⟩,
      congrArg SSet.π₀.mk (Subtype.ext (hval _))⟩
  refine ⟨hregular _ (Or.inl ?_), hregular _ (Or.inr ?_), ?_, ?_, ?_⟩
  · exact ((congrArg Local.face hl).trans (Local.face_faceHom_comp _ _ gl)).le.trans
      (Local.embFace_mono _ _ (Local.le_topFace _))
  · exact ((congrArg Local.face hr).trans (Local.face_faceHom_comp _ _ gr)).le.trans
      (Local.embFace_mono _ _ (Local.le_topFace _))
  · obtain ⟨gc, hc⟩ := Local.pairFace_eq_faceHom
      (α := SimplexCategory.mkOfLe (n := 3) 0 3 (by decide)) (β := SimplexCategory.δ (1 : Fin 3))
      (v := Local.longVertices) (fun q ↦ by fin_cases q <;> rfl) (fun q ↦ by fin_cases q <;> rfl)
    have hf : Local.face (d := Local.Index.mk 1 (cellIndex 1 1)) (pairFace
        (SimplexCategory.mkOfLe (n := 3) 0 3 (by decide)) (SimplexCategory.δ (1 : Fin 3))) ∈
          Local.pairRegion := pairFace_mem (by decide) (by decide)
    obtain ⟨g, hg⟩ := Local.exists_faceHom_comp
      (d := (lastTwo j).obj (Local.Index.mk 1 (cellIndex 1 1))) _ _
      (le_embFace_cubeBox Local.longVertices (Function.Embedding.refl (Fin 1))
        ((hface _ _ hf).trans ((congrArg Local.face hc).trans
          (Local.face_faceHom_comp _ _ gc)) |>.le.trans
            (Local.embFace_mono _ _ (Local.le_topFace _))))
    exact exists_π₀_mk_pairFamilies_long hm g t _ ((hval _).trans (congrArg
      (fun x ↦ ((pairFamilies j k hk).app _).app (op ⦋0⦌) (x, t)) (Subtype.ext hg.symm)))
  · refine hasIdleEdge_of_surjects (CriticalData.IsInFiltration m) _ _ _ fun p hp ↦ ?_
    erw [hval] at hp ⊢
    refine surjectsOntoTimesFrom_pairFamilies _ t ?_ p hp
    refine Or.inl ⟨fun u hu ↦ ?_, fun a ha ↦ ?_⟩
    · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1
        ((Finset.ext_iff.1 (congrArg (fun G ↦ G.1 0) (hface _ _ _)) u).1 hu)
      clear hu
      revert q
      decide
    · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1
        ((Finset.ext_iff.1 (congrArg (fun G ↦ G.1 1) (hface _ _ _)) a).1 ha)
      rfl
  · refine hasIdleEdge_of_surjects (CriticalData.IsInFiltration m) _ _ _ fun p hp ↦ ?_
    erw [hval] at hp ⊢
    refine surjectsOntoTimesFrom_pairFamilies _ t ?_ p hp
    refine Or.inr ⟨fun u hu ↦ ?_, fun a ha ↦ ?_⟩
    · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1
        ((Finset.ext_iff.1 (congrArg (fun G ↦ G.1 0) (hface _ _ _)) u).1 hu)
      clear hu
      revert q
      decide
    · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1
        ((Finset.ext_iff.1 (congrArg (fun G ↦ G.1 1) (hface _ _ _)) a).1 ha)
      rfl

end CobordismGeneral.Values

end
