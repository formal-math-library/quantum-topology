import Canon.CobordismGeneral.Generation.Proofs.Exports.ShiftedMap
import Canon.CobordismGeneral.Values.Proofs.Forced.PairMember
import Canon.CobordismGeneral.Values.Proofs.Forced.PlanarSubmersion

/-!
# A cancelling pair in the shifted placement is a member of births

Read in the last two directions, the configuration of a pair with the square of the first time of
the plane has regular boxes without critical points, a long box joined through a birth to one
without critical points, and idle bottom and top.  Its handle of higher index has index one above
the number of the negative vectors.

## Main results

* `CobordismGeneral.Values.isBirthMember_shiftedMap`: the conditions of a member of a birth.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (part corep Sub)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Sites (pairProfile pairGrid)
open CobordismGeneral.Generation

noncomputable section

namespace CobordismGeneral.Values

variable {j c : ℕ} {P : Type} [TopologicalSpace P] [T2Space P]
  (V : C(P, FramingSpace (c + 2) (j + 3))) (hc : c ≤ j + 1)
  (hV : ∀ p i l, (V p).1 i ⬝ᵥ (V p).1 l = if i = l then 1 else 0)
  {S : SSet.{0}} (Rd : DimensionOne.SimplexReading S P) {d : Local.Index (j + 3)}

/-- **The regular boxes have no critical points.** -/
theorem shiftedMap_mem_filtration_zero_of_regular
    (x : ((part (cubeRegion (j + 1))).toDiagram.obj d) _⦋0⦌) (t : S _⦋0⦌)
    (hx : IsOverRegularBox (Local.face x.1)) :
    (filtration (j + 2) 0).Mem (((shiftedMap V hc hV Rd).app d).app (op ⦋0⦌) (x, t)).1 := by
  change HasCriticalPointsIn _ ((isProfileModel_shiftedPair (V := V) hc x.1 x.2).family
    (shiftedLabel V).continuous.continuousOn (Rd.read t))
  by_cases ho : (colour x.1).isSome
  swap
  · refine (isProfileModel_shiftedPair (V := V) hc x.1 x.2).hasCriticalPointsIn
      (fun _ ↦ (shiftedLabel V).continuous.continuousOn) _ fun i _ _ _ _ _ _ _ _ ↦ ?_
    rw [Option.not_isSome_iff_eq_none.1 ho] at i
    exact i.elim0
  refine (isPlanarModel_shiftedPair hc x.1 x.2 ho).hasCriticalPointsIn_shifted
    (IsSmoothAlongFibres.of_contDiff (by unfold pairProfile; fun_prop)) hV _
    fun p z _ hz _ hT hd _ _ _ ↦ ?_
  have hz1 := hz 1
  rw [(faceGrid_shiftedGrid (pairGrid P) x.1 (by simp)).1,
    (faceGrid_shiftedGrid (pairGrid P) x.1 (by simp)).2] at hz1
  simp only [lastSpan, (faceGrid_shiftedGrid (pairGrid P) x.1
    (r := Fin.last (j + 2)) (by simp)).1, (faceGrid_shiftedGrid (pairGrid P) x.1
    (r := Fin.last (j + 2)) (by simp)).2] at hT
  exact absurd hd (deriv_pairProfile_ne_zero_of_regularBox (j := j + 1) x.1 hx hz1 hT)

/-- **The idle faces have no turns of the second time of the plane.** -/
theorem surjectsOntoTimesFrom_shiftedMap
    (x : ((part (cubeRegion (j + 1))).toDiagram.obj d) _⦋0⦌) (t : S _⦋0⦌)
    (h : ((∀ u ∈ (lastFace (j + 1) (Local.face x.1)).1 0, (1 : Fin 4) ≤ u) ∧
        ∀ a ∈ (lastFace (j + 1) (Local.face x.1)).1 1, a = (0 : Fin 3)) ∨
      (∀ u ∈ (lastFace (j + 1) (Local.face x.1)).1 0, u ≤ (2 : Fin 4)) ∧
        ∀ a ∈ (lastFace (j + 1) (Local.face x.1)).1 1, a = (2 : Fin 3)) :
    ∀ p ∈ ((((shiftedMap V hc hV Rd).app d).app (op ⦋0⦌) (x, t)).1 :
        StructuredFamily (fieldStructure (labelType (j + 3))) _ _ _).family.total,
      SurjectsOntoTimesFrom (verticalTangent ((((shiftedMap V hc hV Rd).app d).app (op ⦋0⦌)
        (x, t)).1 : StructuredFamily (fieldStructure (labelType (j + 3))) _ _ _).family.total p)
        (planeDir j 1).castSucc := by
  have hμ : IsSmoothAlongFibres (fun q : ℝ × P ↦ pairProfile 0 q.1) univ :=
    IsSmoothAlongFibres.of_contDiff (by unfold pairProfile; fun_prop)
  refine surjectsOntoTimesFrom_of_plane_missed (isProfileModel_shiftedPair (V := V) hc x.1 x.2)
    (isSmoothAlongFibres_shiftedProfile hμ) (shiftedLabel V).continuous.continuousOn (Rd.read t)
    fun _ s z hz hd ↦ ?_
  have h0 : z 0 = 0 := by simpa [fibreDeriv_shiftedProfile hμ] using hd
  have hz1 := hz 1
  rw [(faceGrid_shiftedGrid (pairGrid P) x.1 (by simp)).1,
    (faceGrid_shiftedGrid (pairGrid P) x.1 (by simp)).2] at hz1
  simp only [shiftedProfile, h0, zero_pow two_ne_zero, zero_add, lastSpan,
    (faceGrid_shiftedGrid (pairGrid P) x.1 (r := Fin.last (j + 2)) (by simp)).1,
    (faceGrid_shiftedGrid (pairGrid P) x.1 (r := Fin.last (j + 2)) (by simp)).2]
  exact pairProfile_notMem_of_idle (j := j + 1) x.1 h hz1

omit V hV Rd in
/-- At the end of the path the long box has no critical points. -/
theorem hasCriticalPointsIn_shiftedLong_of_one
    {W : C(P × unitInterval, FramingSpace (c + 2) (j + 3))}
    (hW : ∀ p i l, (W p).1 i ⬝ᵥ (W p).1 l = if i = l then 1 else 0)
    (z : Local.Index.mk 1 (cubeIndex (j + 3)) ⟶ d) (ho : (colour z).isSome) {a : SimplexCategory}
    (g : C(Canon.TopologicalSimplex a.len, P × unitInterval)) (hg : ∀ s, ((g s).2 : ℝ) = 1)
    {Q : CriticalData (j + 3) → Prop} :
    HasCriticalPointsIn Q ((isProfileModel_shiftedLong (V := W) hc z).family
      (shiftedLabel W).continuous.continuousOn g) := by
  refine (isPlanarModel_shiftedLong hc z ho).hasCriticalPointsIn_shifted
    (IsSmoothAlongFibres.of_contDiff_param (g := fun z : ℝ × ℝ ↦ pairProfile z.2 z.1)
      (by unfold pairProfile; fun_prop) (φ := fun p : P × unitInterval ↦ (p.2 : ℝ))
      (continuous_subtype_val.comp continuous_snd) univ) hW g ?_
  rintro _ w ⟨s, rfl⟩ - - - hd J - -
  change deriv (pairProfile ((g s).2 : ℝ)) (w 1) = 0 at hd
  rw [hg s] at hd
  exact absurd hd (deriv_pairProfile_one_ne_zero _)

/-- **The long box is joined through a birth to one without critical points.** -/
theorem exists_π₀_mk_shiftedMap_long (g : Local.Index.mk 1 (cubeIndex (j + 3)) ⟶ d) (t : S _⦋0⦌) :
    ∃ z : ((filtration (j + 2) 0).toDiagram.obj d) _⦋0⦌,
      SSet.π₀.mk (((shiftedMap V hc hV Rd).app d).app (op ⦋0⦌)
          (((longRegion (j + 1)).app d).app (op ⦋0⦌) g, t)) =
        SSet.π₀.mk (((Sub.homOfLE (monotone_filtration (c + 2).zero_le)).app d).app (op ⦋0⦌)
          z) := by
  let X := corep (Local.Index.mk 1 (cubeIndex (j + 3))) ⋙ tensorRight S
  let G : X ⋙ tensorRight Δ[1] ⟶ (filtration (j + 2) (c + 2)).toDiagram :=
    shiftedBend V hc hV Rd
  let q : (X.obj d) _⦋0⦌ := (g, t)
  have e : SSet.π₀.mk (((SSet.ι₀ : X.obj d ⟶ _) ≫ G.app d).app (op ⦋0⦌) q) =
      SSet.π₀.mk (((SSet.ι₁ : X.obj d ⟶ _) ≫ G.app d).app (op ⦋0⦌) q) :=
    (Canon.IsHomotopic.of_homotopy (G.app d) rfl rfl).π₀_mk_eq q
  have hmem : (filtration (j + 2) 0).Mem
      (((SSet.ι₁ : X.obj d ⟶ _) ≫ G.app d).app (op ⦋0⦌) q).1 := by
    change HasCriticalPointsIn _ ((isProfileModel_shiftedLong
        (V := V.comp (ContinuousMap.fst : C(P × unitInterval, P))) hc
      g).family
        (shiftedLabel (V.comp (ContinuousMap.fst : C(P × unitInterval, P)))).continuous.continuousOn
        ((Rd.read t).prodMk (edgeParam ((SSet.ι₁ : X.obj d ⟶ _).app (op ⦋0⦌) q).2)))
    generalize hW : V.comp (ContinuousMap.fst : C(P × unitInterval, P)) = W
    have hW' : ∀ p i l, (W p).1 i ⬝ᵥ (W p).1 l = if i = l then 1 else 0 := by
      subst hW
      exact fun p ↦ hV p.1
    by_cases ho : (colour g).isSome
    swap
    · refine (isProfileModel_shiftedLong (V := W) hc g).hasCriticalPointsIn
        (fun _ ↦ (shiftedLabel W).continuous.continuousOn) _ fun i _ _ _ _ _ _ _ _ ↦ ?_
      rw [Option.not_isSome_iff_eq_none.1 ho] at i
      exact i.elim0
    refine hasCriticalPointsIn_shiftedLong_of_one hc hW' g ho _ fun s ↦ edgeParam_ι₁ q s
  refine ⟨⟨_, hmem⟩, ?_⟩
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    (start_shiftedBend V hc hV Rd) d) (op ⦋0⦌)) q
  exact (congrArg SSet.π₀.mk h₁.symm).trans e

/-- **The configurations are members of births**, read in the last two directions. -/
theorem isBirthMember_shiftedMap (s : S _⦋0⦌) :
    IsBirthMember (toLastTwo (j + 1) (cubeAll Local.pairRegion (j + 1) ≫
        Local.insertParam (part (cubeRegion (j + 1))).toDiagram s ≫ shiftedMap V hc hV Rd))
      (Functor.whiskerLeft (lastTwo (j + 1))
        (Sub.homOfLE (monotone_filtration (c + 2).zero_le))) := by
  let v := Local.insertParam (part (cubeRegion (j + 1))).toDiagram s ≫ shiftedMap V hc hV Rd
  have hval : ∀ {d : Local.Index (j + 3)} (x : ((part (cubeRegion (j + 1))).toDiagram.obj d) _⦋0⦌),
      (v.app d).app (op ⦋0⦌) x = ((shiftedMap V hc hV Rd).app d).app (op ⦋0⦌) (x, s) :=
    fun {d} x ↦ by
      change ((shiftedMap V hc hV Rd).app d).app (op ⦋0⦌)
        (x, S.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op s) = _
      rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id,
        CategoryTheory.Functor.map_id]
      rfl
  have hface := fun {a b : ℕ} (α : ⦋a⦌ ⟶ ⦋3⦌) (β : ⦋b⦌ ⟶ ⦋2⦌) hf ↦
    lastFace_toLastTwo_cubeAll (t := Local.pairRegion) (j + 1)
      (d := Local.Index.mk 1 (cellIndex a b)) (l := op ⦋0⦌) ⟨pairFace α β, hf⟩
  obtain ⟨⟨gl, hl⟩, gr, hr⟩ := Local.exists_pairFace_regularBoxes
  have hregular : ∀ {α : ⦋1⦌ ⟶ ⦋3⦌} {β : ⦋1⦌ ⟶ ⦋2⦌} (hf) ,
      (Local.face (pairFace α β) ≤ Local.embFace (q := Local.unitIndex)
          (Local.boxVertices 0 1 (by decide) 0 1 (by decide)) (Function.Embedding.refl (Fin 1))
          (Local.topFace 1 Local.unitIndex) ∨
        Local.face (pairFace α β) ≤ Local.embFace (q := Local.unitIndex)
          (Local.boxVertices 2 3 (by decide) 1 2 (by decide)) (Function.Embedding.refl (Fin 1))
          (Local.topFace 1 Local.unitIndex)) →
      ∃ z, SSet.π₀.mk (((toLastTwo (j + 1) (cubeAll Local.pairRegion (j + 1) ≫ v)).app
          (Local.Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌) ⟨pairFace α β, hf⟩) =
        SSet.π₀.mk (((Functor.whiskerLeft (lastTwo (j + 1)) (Sub.homOfLE (monotone_filtration
          (c + 2).zero_le))).app (Local.Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌) z) := fun hf h ↦
    ⟨⟨_, shiftedMap_mem_filtration_zero_of_regular V hc hV Rd _ s
        (h.imp (hface _ _ hf).le.trans (hface _ _ hf).le.trans)⟩,
      congrArg SSet.π₀.mk (hval _)⟩
  refine ⟨hregular _ (Or.inl ?_), hregular _ (Or.inr ?_), ?_, ?_, ?_⟩
  · exact ((congrArg Local.face hl).trans (Local.face_faceHom_comp _ _ gl)).le.trans
      (Local.embFace_mono _ _ (Local.le_topFace _))
  · exact ((congrArg Local.face hr).trans (Local.face_faceHom_comp _ _ gr)).le.trans
      (Local.embFace_mono _ _ (Local.le_topFace _))
  · obtain ⟨gc, hc'⟩ := Local.pairFace_eq_faceHom
      (α := SimplexCategory.mkOfLe (n := 3) 0 3 (by decide)) (β := SimplexCategory.δ (1 : Fin 3))
      (v := Local.longVertices) (fun q ↦ by fin_cases q <;> rfl) (fun q ↦ by fin_cases q <;> rfl)
    have hf : Local.face (d := Local.Index.mk 1 (cellIndex 1 1)) (pairFace
        (SimplexCategory.mkOfLe (n := 3) 0 3 (by decide)) (SimplexCategory.δ (1 : Fin 3))) ∈
          Local.pairRegion := pairFace_mem (by decide) (by decide)
    obtain ⟨g, hg⟩ := Local.exists_faceHom_comp
      (d := (lastTwo (j + 1)).obj (Local.Index.mk 1 (cellIndex 1 1))) _ _
      (le_embFace_cubeBox Local.longVertices (Function.Embedding.refl (Fin 1))
        ((hface _ _ hf).trans ((congrArg Local.face hc').trans
          (Local.face_faceHom_comp _ _ gc)) |>.le.trans
            (Local.embFace_mono _ _ (Local.le_topFace _))))
    obtain ⟨z, hz⟩ := exists_π₀_mk_shiftedMap_long V hc hV Rd g s
    exact ⟨z, (congrArg SSet.π₀.mk ((hval _).trans (congrArg
      (fun x ↦ ((shiftedMap V hc hV Rd).app _).app (op ⦋0⦌) (x, s)) (Subtype.ext hg.symm)))).trans
        hz⟩
  · refine hasIdleEdge_of_surjects (CriticalData.IsInFiltration (c + 2)) _ _ _ fun p hp ↦ ?_
    erw [hval] at hp ⊢
    refine surjectsOntoTimesFrom_shiftedMap V hc hV Rd _ s ?_ p hp
    refine Or.inl ⟨fun u hu ↦ ?_, fun a ha ↦ ?_⟩
    · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1
        ((Finset.ext_iff.1 (congrArg (fun G ↦ G.1 0) (hface _ _ _)) u).1 hu)
      clear hu
      revert q
      decide
    · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1
        ((Finset.ext_iff.1 (congrArg (fun G ↦ G.1 1) (hface _ _ _)) a).1 ha)
      rfl
  · refine hasIdleEdge_of_surjects (CriticalData.IsInFiltration (c + 2)) _ _ _ fun p hp ↦ ?_
    erw [hval] at hp ⊢
    refine surjectsOntoTimesFrom_shiftedMap V hc hV Rd _ s ?_ p hp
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
