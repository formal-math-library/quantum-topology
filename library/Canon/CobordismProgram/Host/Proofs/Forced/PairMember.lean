import Canon.CobordismGeneral.Values.Proofs.Forced.PairMember
import Canon.CobordismProgram.Host.Proofs.Models.PairClasses
import Canon.CobordismProgram.Host.Proofs.Forced.IdleEdge
import Canon.CobordismProgram.Host.Proofs.Models.PairClasses

/-!
# The configurations of the steps by pairs are members of births, in a host

Read in the last two directions, a configuration of the standard cubic has regular boxes without
critical points, its long box is joined through a birth to one without critical points, and on the
bottom and the top the cubic misses the box, so that they are idle. This is shown here in the
classes of a host, for models level in the last coordinate.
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

open CobordismGeneral CobordismGeneral.Values

namespace CobordismProgram.Host

variable [Host]

variable {j k : ℕ} {hk : k + 1 ≤ j + 2} {c : Local.Index (j + 2)}

/-- The moving long boxes at level parameters are members by their index. -/
theorem profile_bend (j k : ℕ) (hk : k + 1 ≤ j + 2) {c : Local.Index (j + 2)} {l :
    SimplexCategoryᵒᵖ}
    (g : Local.Index.mk 1 (cubeIndex (j + 2)) ⟶ c)
    (u : (framingSimplices (k + 1) (j + 2)).obj l) (e : (Δ[1] : SSet.{0}).obj l) {K : ℕ}
    (hu : ∀ s i, ((singReading _).read u s : FramingSpace (k + 1) (j + 2)).1 i
      (Fin.last (j + 1)) = 0)
    (hQ : HasCriticalPointsIn (CriticalData.IsInFiltration K)
      (((isBirthModel_longCubeGrid (k + 1) g).isProfileModel_standardFrame
        (cylinderFraming (pairFraming j k)) k.succ_pos hk).family
          (framingLabel (cylinderFraming (pairFraming j k))).continuous.continuousOn
          (((singReading _).read u).prodMk (edgeParam e)) (a := l.unop))) :
    (filtration (j + 1) K).Mem
      (((bendFamilies j k hk).app c).app l ((g, u), e)) :=
  Host.profile_along _ _ (IsLevelFraming.orthLast (B := (singReading _).read u) hu)
    (IsLevelFraming.isLevelLabel_framingLabel
      (IsLevelFraming.orthLast (B := (singReading _).read u) hu)) hQ

/-- **The long boxes are joined through births to boxes without critical points.** -/
theorem exists_π₀_mk_pairFamilies_long {m : ℕ} (hm : k + 2 ≤ m)
    (g : Local.Index.mk 1 (cubeIndex (j + 2)) ⟶ c)
    (t : (framingSimplices (k + 1) (j + 1)) _⦋0⦌)
    (y : ((filtration (j + 1) m).toDiagram.obj c) _⦋0⦌)
    (hy : y.1 = ((pairFamilies j k hk).app c).app (op ⦋0⦌)
      (((longRegion j).app c).app (op ⦋0⦌) g, (levelSimplices (k + 1) (j + 1)).app _ t)) :
    ∃ z : ((filtration (j + 1) 0).toDiagram.obj c) _⦋0⦌, SSet.π₀.mk y =
      SSet.π₀.mk (((Sub.homOfLE (monotone_filtration m.zero_le)).app c).app (op ⦋0⦌) z) := by
  let X₀ := corep (Local.Index.mk 1 (cubeIndex (j + 2)))
  let X := X₀ ⋙ tensorRight (framingSimplices (k + 1) (j + 1))
  let ψ : X ⟶ X₀ ⋙ tensorRight (framingSimplices (k + 1) (j + 2)) :=
    Functor.whiskerLeft X₀
      ((MonoidalCategory.curriedTensor SSet).flip.map (levelSimplices (k + 1) (j + 1)))
  let G : X ⋙ tensorRight Δ[1] ⟶ (filtration (j + 1) m).toDiagram :=
    Sub.lift (Functor.whiskerRight ψ (tensorRight Δ[1]) ≫ bendFamilies j k hk) _ fun z ↦
      monotone_filtration hm _ (profile_bend j k hk _ _ _ (read_levelSimplices_apply_last j k z.1.2)
        (((isBirthModel_longCubeGrid (k + 1) z.1.1).isProfileModel_standardFrame
          (cylinderFraming (pairFraming j k)) k.succ_pos hk).hasCriticalPointsIn_isInFiltration_succ
            _ (isBirthModel_longCubeGrid (k + 1) z.1.1).smooth
              (((singReading _).read ((levelSimplices (k + 1) (j + 1)).app _ z.1.2)).prodMk
                (edgeParam z.2)) fun s X _ _ _ _ ↦
                lt_of_lt_of_eq three_pos (iteratedDeriv_pairProfile _ X).2.2.symm))
  let q : (X.obj c) _⦋0⦌ := (g, t)
  have e : SSet.π₀.mk (((SSet.ι₀ : X.obj c ⟶ _) ≫ G.app c).app (op ⦋0⦌) q) =
      SSet.π₀.mk (((SSet.ι₁ : X.obj c ⟶ _) ≫ G.app c).app (op ⦋0⦌) q) :=
    (Canon.IsHomotopic.of_homotopy (G.app c) rfl rfl).π₀_mk_eq q
  refine ⟨⟨_, profile_bend j k hk g _ _ (read_levelSimplices_apply_last j k t)
      (((isBirthModel_longCubeGrid (k + 1) g).isProfileModel_standardFrame
      (cylinderFraming (pairFraming j k)) k.succ_pos hk).hasCriticalPointsIn_of_forall_deriv_ne _
        (isBirthModel_longCubeGrid (k + 1) g).smooth
        (((singReading _).read ((levelSimplices (k + 1) (j + 1)).app _ t)).prodMk
          (edgeParam ((SSet.ι₁ : X.obj c ⟶ _).app (op ⦋0⦌) q).2)) fun s X _ _ ↦ ?_)⟩,
    Eq.trans (congrArg SSet.π₀.mk (Subtype.ext (hy.trans ?_))) e⟩
  · exact (congrArg (fun u : ℝ ↦ deriv (pairProfile u) X) (edgeParam_ι₁ q s)).trans_ne
      (deriv_pairProfile_one_ne_zero X)
  · let q' : ((X₀ ⋙ tensorRight (framingSimplices (k + 1) (j + 2))).obj c) _⦋0⦌ :=
      (g, (levelSimplices (k + 1) (j + 1)).app _ t)
    have h₁ : ((start (X₀ ⋙ tensorRight _) ≫ bendFamilies j k hk).app c).app (op ⦋0⦌) q' =
        ((Functor.whiskerRight (longRegion j) (tensorRight _) ≫ pairFamilies j k hk).app c).app
          (op ⦋0⦌) q' := by rw [start_bendFamilies]
    rw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app,
      ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h₁
    exact h₁.symm

variable {m : ℕ}

/-- **The configurations are members of births**, read in the last two directions. -/
theorem isBirthMember_pairFamilies (hm : k + 2 ≤ m)
    (t : (framingSimplices (k + 1) (j + 1)) _⦋0⦌)
    (v : (part (cubeRegion j)).toDiagram ⟶ (filtration (j + 1) m).toDiagram)
    (hv : v ≫ (filtration (j + 1) m).ι =
      Local.insertParam (part (cubeRegion j)).toDiagram ((levelSimplices (k + 1) (j + 1)).app _ t) ≫
          pairFamilies j k hk) :
    IsBirthMember (toLastTwo j (cubeAll Local.pairRegion j ≫ v))
      (Functor.whiskerLeft (lastTwo j) (Sub.homOfLE (monotone_filtration m.zero_le))) := by
  have hlev := read_levelSimplices_apply_last (l := op ⦋0⦌) j k t
  have hlong := fun {c : Local.Index (j + 2)} g ↦
    exists_π₀_mk_pairFamilies_long (hk := hk) (c := c) hm g t
  generalize (levelSimplices (k + 1) (j + 1)).app _ t = t' at hv hlev hlong
  have hval : ∀ {c : Local.Index (j + 2)} (x : ((part (cubeRegion j)).toDiagram.obj c) _⦋0⦌),
      ((v.app c).app (op ⦋0⦌) x).1 = ((pairFamilies j k hk).app c).app (op ⦋0⦌) (x, t') :=
    fun {c} x ↦ by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hv c) (op ⦋0⦌)) x
      refine h.trans ?_
      change ((pairFamilies j k hk).app c).app (op ⦋0⦌)
        (x, (framingSimplices (k + 1) (j + 2)).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op t') = _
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
    ⟨⟨((pairFamilies j k hk).app _).app (op ⦋0⦌) (_, t'), pairFamilies_mem j k hk (_, t') hlev
      (pairFamilies_mem_filtration_zero_of_regularBox j k hk (_, t')
        (h.imp (hface _ _ hf).le.trans (hface _ _ hf).le.trans))⟩,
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
    exact hlong g _ ((hval _).trans (congrArg
      (fun x ↦ ((pairFamilies j k hk).app _).app (op ⦋0⦌) (x, t')) (Subtype.ext hg.symm)))
  · refine hasIdleEdge_of_surjects m _ _ _ fun p hp ↦ ?_
    erw [hval] at hp ⊢
    refine surjectsOntoTimesFrom_pairFamilies _ t' ?_ p hp
    refine Or.inl ⟨fun u hu ↦ ?_, fun a ha ↦ ?_⟩
    · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1
        ((Finset.ext_iff.1 (congrArg (fun G ↦ G.1 0) (hface _ _ _)) u).1 hu)
      clear hu
      revert q
      decide
    · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1
        ((Finset.ext_iff.1 (congrArg (fun G ↦ G.1 1) (hface _ _ _)) a).1 ha)
      rfl
  · refine hasIdleEdge_of_surjects m _ _ _ fun p hp ↦ ?_
    erw [hval] at hp ⊢
    refine surjectsOntoTimesFrom_pairFamilies _ t' ?_ p hp
    refine Or.inr ⟨fun u hu ↦ ?_, fun a ha ↦ ?_⟩
    · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1
        ((Finset.ext_iff.1 (congrArg (fun G ↦ G.1 0) (hface _ _ _)) u).1 hu)
      clear hu
      revert q
      decide
    · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1
        ((Finset.ext_iff.1 (congrArg (fun G ↦ G.1 1) (hface _ _ _)) a).1 ha)
      rfl

end CobordismProgram.Host

end
