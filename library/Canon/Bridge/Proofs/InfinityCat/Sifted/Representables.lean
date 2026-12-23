import Canon.Bridge.Proofs.InfinityCat.EquivalenceStronglyInitial
import Canon.Bridge.Proofs.InfinityCat.KanExtensions.CoherentPoints
import Canon.Bridge.Proofs.InfinityCat.Presheaves.InitialUniversal
import Canon.Bridge.Proofs.InfinityCat.Presheaves.TwistedArrowInitial
import Canon.Bridge.Proofs.InfinityCat.Representability.Representable
import Canon.Bridge.Proofs.InfinityCat.Sifted.ClosedUnderSiftedColimits
import Canon.InfinityFoundations.Yoneda
import Canon.Lemmas.CobordismGeneral.Localisation.Components
import Canon.Lemmas.InfinityCat.ConstantFamilyCoproducts
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.KanNerveConstColimit
import Canon.Lemmas.InfinityCat.LeftFibrationInvertible
import Canon.Lemmas.InfinityCat.StronglyInitialInvariant
import Canon.Lemmas.InfinityCat.UniversalArrowProducts

/-!
# Representable presheaves lie in the sifted cocompletion

A representable presheaf has a universal arrow out of the point, its value at the identity.  As
every space is a colimit of points, such a presheaf turns coproducts into products.

See more: Lurie, *Higher topos theory*, Proposition 5.5.8.10 (1) and Proposition 5.1.3.2.

## Main results

* `InfinityCat.exists_isUniversalArrow_of_isYonedaEmbedding`: the universal element.
* `InfinityCat.exists_factorization_siftedCocompletion`: a Yoneda embedding factors through the
  sifted cocompletion.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Limits Opposite SSet
open InfinityFoundations (IsYonedaEmbedding classifiedFibration pointedSpacesProjection
  adjointFunctor)
open InfinityCat.DiscreteDiagram (sset)

noncomputable section

namespace InfinityCat

/-- An equivalence over the base between left fibrations pulls back to an equivalence. -/
theorem IsEquivalenceOver.isEquivalence_pullback {X Y S T : SSet.{u}} [Quasicategory T]
    {p : X ⟶ S} {q : Y ⟶ S} {e : X ⟶ Y} (he : IsEquivalenceOver p q e) (hp : leftFibrations p)
    (hq : leftFibrations q) {X' Y' : SSet.{u}} {f : T ⟶ S} {iX : X' ⟶ X} {p' : X' ⟶ T}
    (hX : IsPullback iX p' p f) {iY : Y' ⟶ Y} {q' : Y' ⟶ T} (hY : IsPullback iY q' q f)
    {e' : X' ⟶ Y'} (he₁ : e' ≫ iY = iX ≫ e) (he₂ : e' ≫ q' = p') : IsEquivalence e' := by
  have hp' : leftFibrations p' := MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) hX hp
  have hq' : leftFibrations q' := MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) hY hq
  have := hp'.innerFibration
  have := hq'.innerFibration
  have : Quasicategory X' := quasicategory_of_innerFibration p'
  have : Quasicategory Y' := quasicategory_of_innerFibration q'
  obtain ⟨he₀, g, hg, hXX, hYY⟩ := he
  let g' : Y' ⟶ X' := hX.lift (iY ≫ g) q' (by rw [Category.assoc, hg, hY.w])
  have key : ∀ {A Z Z' : SSet.{u}} {r : Z ⟶ S} {r' : Z' ⟶ T} {iZ : Z' ⟶ Z}
      (_ : IsPullback iZ r' r f) (_ : leftFibrations r) (F G : A ⟶ Z) (_ : F ≫ r = G ≫ r)
      (i : Z' ⟶ A) (F' G' : Z' ⟶ Z'), AreNaturallyEquivalentOver r F G →
      F' ≫ iZ = i ≫ F → F' ≫ r' = r' → G' ≫ iZ = i ≫ G → G' ≫ r' = r' →
      AreNaturallyEquivalent F' G' := by
    intro A Z Z' r r' iZ hZ hr F G _ i F' G' hFG hF hF' hG hG'
    have hr' : leftFibrations r' :=
      MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) hZ hr
    obtain ⟨h, h₀, h₁, hh, -⟩ := hFG.exists_invertibleTransformation
    let k : Z' ⊗ Δ[1] ⟶ Z' := hZ.lift (i ▷ Δ[1] ≫ h) (fst _ _ ≫ r') (by
      rw [Category.assoc, hh, whiskerRight_fst_assoc, ← reassoc_of% hF, hZ.w, reassoc_of% hF',
        Category.assoc])
    refine ⟨k, hZ.hom_ext ?_ ?_, hZ.hom_ext ?_ ?_, fun z => ?_⟩
    · rw [Category.assoc, hZ.lift_fst, ι₀_comp_assoc, h₀, hF]
    · rw [Category.assoc, hZ.lift_snd, ι₀_fst_assoc, hF']
    · rw [Category.assoc, hZ.lift_fst, ι₁_comp_assoc, h₁, hG]
    · rw [Category.assoc, hZ.lift_snd, ι₁_fst_assoc, hG']
    · refine CobordismGeneral.Localisation.isInvertibleEdge_mk' (hr'.isInvertibleEdge_of_map ?_)
      rw [← SSet.yonedaEquiv_comp, Category.assoc, hZ.lift_snd, component_fst_comp]
      exact ⟨(SSet.Edge.InvStruct.invStructId _).ofEq rfl⟩
  refine ⟨inferInstance, inferInstance, g', ?_, ?_⟩
  · refine key hX hp (𝟙 X) (e ≫ g) (by rw [Category.id_comp, Category.assoc, hg]; exact he₀.symm)
      iX (𝟙 X') (e' ≫ g') hXX ?_ ?_ ?_ ?_
    · rw [Category.id_comp, Category.comp_id]
    · rw [Category.id_comp]
    · rw [Category.assoc, hX.lift_fst, reassoc_of% he₁]
    · rw [Category.assoc, hX.lift_snd, he₂]
  · refine key hY hq (g ≫ e) (𝟙 Y) (by rw [Category.id_comp, Category.assoc, he₀, hg])
      iY (g' ≫ e') (𝟙 Y') hYY ?_ ?_ ?_ ?_
    · rw [Category.assoc, he₁, hX.lift_fst_assoc, Category.assoc]
    · rw [Category.assoc, he₂, hX.lift_snd]
    · rw [Category.id_comp, Category.comp_id]
    · rw [Category.id_comp]

variable {C : SSet.{w + 1}} [Quasicategory C]

/-- The value at the identity of `c` is a universal arrow of the representable presheaf of
`c`. -/
theorem exists_isUniversalArrow_of_isYonedaEmbedding {j : C ⟶ presheaves.{w} C}
    (hj : IsYonedaEmbedding j) (c : C _⦋0⦌) :
    ∃ (b : C.op _⦋0⦌) (η : SSet.Edge kanComplexNerve.point.{w}
        ((homOfVertex (j.app _ c)).app _ b)), IsUniversalArrow (homOfVertex (j.app _ c)) η := by
  have : Quasicategory kanComplexNerve.{w} := CoherentNerve.quasicategory_simplicialNerve
  have : Quasicategory C.op := JoyalHorn.quasicategory_op
  obtain ⟨htw, χ, hχ⟩ := hj
  have hcl : leftFibrations (classifiedFibration.proj (adjointFunctor j)) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (IsPullback.of_hasPullback _ _).flip (altSlice.leftFibrations_forget _)
  let ι : C.op ⟶ C.op ⊗ C := lift (𝟙 _) (SSet.const c)
  let F := homOfVertex (j.app _ c)
  have hF : ι ≫ adjointFunctor j = F := by
    simp only [ι, F, adjointFunctor, homOfVertex, InfinityFoundations.evaluation,
      MonoidalClosed.uncurry_eq]
    rw [lift_whiskerLeft_assoc, lift_whiskerLeft_assoc, const_comp]
    refine congrArg (· ≫ (ihom.ev C.op).app _) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
    simp only [lift_snd]
    ext n t
    rfl
  -- the fibre of the twisted arrows and its image among the elements of the presheaf
  let Z := pullback (twistedDiagonal C) ι
  have hZ : IsPullback (pullback.fst _ _ : Z ⟶ _) (pullback.snd _ _) (twistedDiagonal C) ι :=
    IsPullback.of_hasPullback _ _
  let W := pullback F pointedSpacesProjection.{w}
  let iW : W ⟶ classifiedFibration (adjointFunctor j) :=
    pullback.map _ _ _ _ ι (𝟙 _) (𝟙 _) (by rw [Category.comp_id, hF])
      (by rw [Category.comp_id, Category.id_comp])
  have hW : IsPullback iW (pullback.fst _ _) (classifiedFibration.proj (adjointFunctor j)) ι := by
    refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _)
      (IsPullback.of_hasPullback (adjointFunctor j) pointedSpacesProjection.{w}).flip
    rw [hF, show iW ≫ pullback.snd (adjointFunctor j) pointedSpacesProjection.{w} =
      pullback.snd F pointedSpacesProjection from
        (pullback.lift_snd _ _ _).trans (Category.comp_id _)]
    exact (IsPullback.of_hasPullback F pointedSpacesProjection.{w}).flip
  let χ' : Z ⟶ W := hW.lift (pullback.fst _ _ ≫ χ) (pullback.snd _ _)
    (by rw [Category.assoc, hχ.1, pullback.condition])
  have hχ' : IsEquivalence χ' :=
    hχ.isEquivalence_pullback htw hcl hZ hW (hW.lift_fst _ _ _) (hW.lift_snd _ _ _)
  -- the identity is initial
  let b₀ : C.op _⦋0⦌ := (twistedDiagonal C ≫ fst _ _).app _ (TwistedArrow.idArrow c)
  obtain ⟨v, hv⟩ : ∃ v : Z _⦋0⦌, (pullback.fst _ _ : Z ⟶ _).app _ v = TwistedArrow.idArrow c := by
    let z : (Δ[0] : SSet.{w + 1}) ⟶ Z := pullback.lift
      (SSet.const (TwistedArrow.idArrow c)) (SSet.const b₀) (by
        rw [const_comp, comp_lift, Category.comp_id, comp_const]
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · rw [lift_fst, const_comp]
          rfl
        · rw [lift_snd, const_comp]
          exact congrArg SSet.const (SSet.TwistedArrow.target_idArrow c))
    refine ⟨z.app _ (stdSimplex.obj₀Equiv.symm 0), ?_⟩
    have := congrArg (fun φ : (Δ[0] : SSet.{w + 1}) ⟶ _ => φ.app _ (stdSimplex.obj₀Equiv.symm 0))
      (show z ≫ pullback.fst _ _ = SSet.const (TwistedArrow.idArrow c) from pullback.lift_fst _ _ _)
    exact this.trans (SSet.const_app_vertex _ _)
  have hsq : IsPullback (pullback.fst _ _ : Z ⟶ _) (stdSimplex.isTerminalObj₀.from _)
      (twistedDiagonal C ≫ snd _ _) (SSet.const c : Δ[0] ⟶ C) := by
    have h₂ : IsPullback ι (stdSimplex.isTerminalObj₀.from C.op) (snd C.op C)
        (SSet.const c : Δ[0] ⟶ C) := by
      refine ⟨⟨by simp [ι]⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => s.fst ≫ fst _ _) (fun s => ?_)
        (fun s => stdSimplex.isTerminalObj₀.hom_ext _ _) (fun s m hm _ => by rw [← hm]; simp [ι])⟩⟩
      refine CartesianMonoidalCategory.hom_ext _ _ (by simp [ι]) ?_
      simp [ι, s.condition]
    have := hZ.paste_vert h₂
    simpa [stdSimplex.isTerminalObj₀.hom_ext (pullback.snd _ _ ≫ _)
      (stdSimplex.isTerminalObj₀.from Z)] using this
  have hinit := TwistedArrow.isStronglyInitial_of_isPullback hsq hv
  obtain ⟨hZq, hWq, g, ⟨h, h₀, h₁, hh⟩, hgW⟩ := hχ'
  have hv' : IsStronglyInitial (g.app _ (χ'.app _ v)) := by
    obtain ⟨I⟩ := (hh v).nonempty_invStruct
    have hx : IsStronglyInitial
        (Z.δ 1 (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ h))) := by
      rw [δ_one_component, h₀]
      exact hinit
    have := hx.of_invStruct I
    rwa [δ_zero_component, h₁] at this
  have hgeq : IsEquivalence g :=
    ⟨hWq, hZq, χ', hgW.symm, AreNaturallyEquivalent.symm ⟨h, h₀, h₁, hh⟩⟩
  have hw := isStronglyInitial_of_isEquivalence hgeq hv'
  have sq : IsPullback (pullback.snd F pointedSpacesProjection.{w}) (pullback.fst _ _)
      (altSlice.forget _) F := (IsPullback.of_hasPullback _ _).flip
  let η : SSet.Edge kanComplexNerve.point.{w}
      (F.app _ ((pullback.fst F pointedSpacesProjection.{w}).app _ (χ'.app _ v))) :=
    SSet.Edge.mk (SSet.yonedaEquiv (lift (SSet.const (χ'.app _ v)) (𝟙 Δ[1]) ≫
      altSlice.family (pullback.snd F pointedSpacesProjection.{w})))
      (by rw [δ_one_component, altSlice.ι₀_family, SSet.const_app_vertex])
      ((δ_zero_component _ _).trans (congrArg (fun φ : W ⟶ _ => φ.app _ (χ'.app _ v))
        ((altSlice.ι₁_family _).trans sq.w)))
  exact ⟨_, η, isUniversalArrow_of_isStronglyInitial sq hw (η := η) rfl⟩

/-- The representable presheaves of a Yoneda embedding lie in the sifted cocompletion. -/
theorem representable_mem_siftedCocompletion (hSop : HasFiniteCoproducts kanComplexNerve.{w}.op)
    {j : C ⟶ presheaves.{w} C} (hj : IsYonedaEmbedding j) (c : C _⦋0⦌) :
    j.app _ c ∈ (siftedCocompletion C).obj (op ⦋0⦌) := by
  have : Quasicategory kanComplexNerve.{w} := CoherentNerve.quasicategory_simplicialNerve
  have : Quasicategory C.op := JoyalHorn.quasicategory_op
  have : Quasicategory C.op.op := JoyalHorn.quasicategory_op
  obtain ⟨v, η, hη⟩ := exists_isUniversalArrow_of_isYonedaEmbedding hj c
  refine (vertex_mem_fullSubcomplex_iff (P := {F | PreservesFiniteCoproducts
    (opFunctor.map (homOfVertex F))}) _).2 ?_
  intro J _ _ q d hd
  obtain ⟨n, ⟨e⟩⟩ := DiscreteDiagram.exists_iso_sset_fin J
  let k := e.hom ▷ Δ[1] ≫ coconeCylinder d
  let a : C.op _⦋0⦌ := opObjEquiv (coconeApex d)
  let b : ULift.{w + 1} (Fin n) → C.op _⦋0⦌ := fun s =>
    opObjEquiv ((SSet.ι₀ ≫ k).app (op ⦋0⦌) s)
  have hd₁ : SSet.ι₁ ≫ coconeCylinder d = SSet.const (coconeApex d) := ι₁_coconeCylinder d
  have hk : IsColimitCocone k (coconeApex d) := by
    rw [isColimitCocone_iff_isColimitCylinder,
      IsColimitCylinder.precomp_iff_rightAnodyne hd₁ e.hom (rightAnodyne.of_isIso _),
      ← isColimitCocone_iff_isColimitCylinder]
    exact isColimitCocone_of_sset hd
  have htgt : ∀ s, (SSet.ι₁ ≫ k).app (op ⦋0⦌) s = coconeApex d := fun s => by
    rw [hk.1, SSet.const_app_vertex]
  let ε : ∀ s, SSet.Edge (X := C.op) a (b s) := fun s =>
    unoppositeEdge (SSet.Edge.mk (MapEdge.component k rfl rfl s).edge
      (MapEdge.component k rfl rfl s).src_eq
      ((MapEdge.component k rfl rfl s).tgt_eq.trans (htgt s)))
  have hprod := hη.nonempty_isLimit_fan_map exists_isColimitCocone_const_point ε
    (exists_unique_family_of_op ε (k := k) hk (fun _ => rfl) fun _ => rfl)
  exact (mapsToColimit_iff_nonempty_isLimit_fan hSop (homOfVertex (j.app _ c)) d e
    (fun s => (ε ⟨s⟩).map (homOfVertex (j.app _ c))) rfl (fun _ => rfl) (fun _ => rfl)).2
      ((nonempty_isLimit_fan_ulift_iff fun s =>
        homotopyHom ((ε ⟨s⟩).map (homOfVertex (j.app _ c)))).1 hprod)

/-- A Yoneda embedding factors through the sifted cocompletion. -/
theorem exists_factorization_siftedCocompletion
    (hSop : HasFiniteCoproducts kanComplexNerve.{w}.op)
    {j : C ⟶ presheaves.{w} C} (hj : IsYonedaEmbedding j) :
    ∃ j' : C ⟶ (siftedCocompletion C : SSet.{w + 1}), j' ≫ (siftedCocompletion C).ι = j :=
  ⟨Subcomplex.lift j (range_le_fullSubcomplex j fun c =>
    (vertex_mem_fullSubcomplex_iff _).1 (representable_mem_siftedCocompletion hSop hj c)),
    Subcomplex.lift_ι _ _⟩

end InfinityCat

end
