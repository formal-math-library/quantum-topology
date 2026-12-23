/-
Pointed algebras over initial units.
-/
import Canon.Bridge.Proofs.InfinityCat.Powers.Fibrations
import Canon.Bridge.Proofs.InfinityCat.Rectification.EquivalentOverNerve
import Canon.Bridge.Proofs.InfinityCat.SectionKan.StepTwo
import Canon.Lemmas.InfinityCat.FreeSections.EmptyCone
import Canon.Lemmas.InfinityCat.CoreKanComplex
import Canon.Lemmas.InfinityCat.InitialOverEdge
import Canon.Lemmas.InfinityCat.KanExtension.PullbackFibreColimit
import Canon.Lemmas.InfinityCat.KanExtension.TerminalCone
import Canon.Lemmas.InfinityCat.KanExtension.Transitivity
import Canon.Lemmas.InfinityCat.KernelTheoryOfFunctors
import Canon.Lemmas.InfinityCat.SectionKan.FreeFamily
import Canon.Lemmas.InfinityCat.SectionKan.LowCellsInstances
import Canon.Lemmas.InfinityCat.SectionKan.LowPairs
import Canon.Lemmas.FieldTheoryResults.DefectTriple.UncurriedEquivalence

/-!
# Algebras over semi-inert maps with an initial unit

Let `p` be symmetric monoidal and let the ends of the coCartesian edges out of the vertices over
the empty pointed set be initial in their fibres.  Then a section over the semi-inert maps that
sends inert maps to coCartesian edges is free on its value at `{*, 1}`: the coproduct of an
object with an initial unit is the object.  So two such sections with equivalent values there
are naturally equivalent over pointed finite sets (Lurie, *Higher algebra*, Proposition
2.1.3.10).

## Main results

* `FieldTheoryResults.DefectTriple.areNaturallyEquivalentOver_semiInert`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat InfinityCat.SectionKan InfinityCat.NerveCone

noncomputable section

namespace FieldTheoryResults.DefectTriple

section EmptyCone

variable {K : Type u} [Category.{0} K] [IsEmpty K] {X S : SSet.{u}}

/-- Maps out of the chains of a cone on nothing are determined by their vertex. -/
theorem eq_const_of_isEmpty (g : nerve (Join K (Fin 1)) ⟶ X) :
    g = SSet.const (g.app _ (nerveEquiv.symm (Join.right (C := K) (0 : Fin 1)))) := by
  ext d x
  let x₀ : (nerve (Join K (Fin 1))) _⦋0⦌ := nerveEquiv.symm (Join.right (C := K) (0 : Fin 1))
  have hx : x = (nerve (Join K (Fin 1))).map (SimplexCategory.const d.unop ⦋0⦌ 0).op x₀ :=
    CategoryTheory.Functor.ext (fun i => (FreeSections.right_position
      ((x : ComposableArrows (Join K (Fin 1)) d.unop.len).obj i)).symm.trans
        (congrArg Join.right (Subsingleton.elim (α := Fin 1) _ _)))
      fun _ _ _ => (FreeSections.subsingleton_emptyJoinHom _ _).elim _ _
  rw [hx]
  exact NatTrans.naturality_apply g _ _

/-- A cone on nothing with vertex initial over the map is a colimit cone. -/
theorem isColimitOver_of_isInitialOver {p : X ⟶ S} {F : nerve (Join K (Fin 1)) ⟶ X}
    (h : IsInitialOver p (F.app _ (nerveEquiv.symm (Join.right (C := K) (0 : Fin 1))))) :
    IsColimitOver p F := by
  intro r f w hfw hf
  let a := FreeSections.toSimplex K (r + 1)
  let b := FreeSections.allVertices K (r + 1)
  let R : (nerve (Join K (Fin (r + 2)))).Subcomplex := rim K (r + 1)
  have hab : a ≫ b = 𝟙 _ := by
    ext d x
    refine CategoryTheory.Functor.ext (fun i => FreeSections.right_position
      ((x : ComposableArrows (Join K (Fin (r + 2))) d.unop.len).obj i))
      fun _ _ _ => (FreeSections.subsingleton_emptyJoinHom _ _).elim _ _
  have hR : ∀ d (x : (nerve (Join K (Fin (r + 2)))).obj d), x ∈ R.obj d →
      a.app d x ∈ (∂Δ[r + 1] : (Δ[r + 1] : SSet.{u}).Subcomplex).obj d := by
    rintro d x ⟨l, hl⟩ hsurj
    obtain ⟨i, hi⟩ := hsurj l
    exact hl i ((FreeSections.right_position _).symm.trans (congrArg Join.right hi))
  have hb : Subcomplex.range ((∂Δ[r + 1] : (Δ[r + 1] : SSet.{u}).Subcomplex).ι ≫ b) ≤ R := by
    rintro d _ ⟨⟨y, hy⟩, rfl⟩
    obtain ⟨l, hl⟩ := not_forall.1 hy
    refine ⟨l, fun i hi => hl ⟨i, ?_⟩⟩
    exact (congrArg (fun φ : (Δ[r + 1] : SSet.{u}) ⟶ _ => stdSimplex.asOrderHom (φ.app d y) i)
      (FreeSections.allVertices_toSimplex (K := K) (r + 1))).symm.trans
        (congrArg FreeSections.position hi)
  let bR : (∂Δ[r + 1] : SSet.{u}) ⟶ (R : SSet.{u}) := Subcomplex.lift _ hb
  obtain ⟨l, hl, hlp⟩ := h r (bR ≫ f) (b ≫ w)
    (by rw [Category.assoc, hfw, Subcomplex.lift_ι_assoc]; rfl) (by
      rw [← hf]
      refine congrArg (f.app _) (Subtype.ext ?_)
      exact ComposableArrows.ext₀ rfl)
  refine ⟨a ≫ l, ?_, by rw [Category.assoc, hlp, ← Category.assoc, hab, Category.id_comp]⟩
  ext d x
  refine (congrArg (fun φ => φ.app d (⟨a.app d x.1, hR d x.1 x.2⟩ :
    (∂Δ[r + 1] : SSet.{u}).obj d)) hl).trans ?_
  exact congrArg (f.app d) (Subtype.ext (congrArg (fun φ => φ.app d x.1) hab))

end EmptyCone

variable {X : SSet.{u}} {p : X ⟶ NFin.{u}}

/-- The end of every coCartesian edge out of a vertex over the empty pointed set is initial in
its fibre. -/
abbrev HasInitialUnits (p : X ⟶ NFin.{u}) : Prop :=
  ∀ (e : X _⦋1⦌) (s : NFin.{u} _⦋0⦌) (w : (fibre p s : SSet.{u}) _⦋0⦌),
    IsCoCartesianEdge p e → p.app _ (X.δ 1 e) = NFin.pt 0 → w.1 = X.δ 0 e →
      IsInitialOver (terminal.from (fibre p s : SSet.{u})) w

/-- The extension of a section to the pointed stage by the identity at its value at the point. -/
abbrev pointedExtension (t : nerve (Sub FinPtd.semiInert) ⟶ X) : nerve (Pointed FinPtd.semiInert
    (FinPtd.of 1)) ⟶ X :=
  nerveMap (Stage.proj _ _) ≫ t

/-- **Such a section is free on the cospan.** -/
theorem isFreeOnCospan_pointedExtension (hp : IsSymmetricMonoidal p) (hu : HasInitialUnits p)
    (t : nerve (Sub FinPtd.semiInert) ⟶ X) :
    FinPtd.isPointedPair.IsFreeOnCospan (p : X ⟶ nerve FinPtd.{u}) (nerveMap (lowProj
        FinPtd.semiInert (FinPtd.of 1) (FinPtd.of 0)))
      (nerveMap (isLow FinPtd.semiInert (FinPtd.of 1) (FinPtd.of 0)).ι ≫ pointedExtension t) := by
  intro h
  let p' : X ⟶ nerve FinPtd.{u} := p
  let c := nerveMap FinPtd.isPointedPair.{u}.cospan
  let v := nerveMap (lowProj FinPtd.semiInert (FinPtd.of 1) (FinPtd.of 0))
  have hpc : IsCoCartesianFibration p' := hp.isCoCartesianFibration
  have := hpc.1
  have sq := IsPullback.of_hasPullback p' (c ≫ v)
  have hq : IsCoCartesianFibration (pullback.snd p' (c ≫ v)) :=
    IsCoCartesianFibration.of_isPullback sq hpc
  have := hq.1
  let F := pullback.lift (f := p') (g := c ≫ v)
    (c ≫ nerveMap (isLow FinPtd.semiInert (FinPtd.of 1) (FinPtd.of 0)).ι ≫ pointedExtension t) (𝟙
        _) h
  refine KanExtension.isColimitOver_of_restriction.{0, u} (q := pullback.snd p' (c ≫ v)) (F := F)
    (P := fun k => k = LowEnd.atZero) (fun w hw => ?_) ?_
  · obtain rfl : w = LowEnd.unit := by cases w <;> first | rfl | exact absurd rfl hw
    have : IsEmpty (KanExtension.Below (fun k => k = LowEnd.atZero)
        ((ComposableArrows.mk₀ LowEnd.unit.{u}).obj 0)) := ⟨fun k => by
      have h₁ : k.left.obj = LowEnd.atZero := k.left.property
      have h₂ : k.left.obj = LowEnd.unit := k.hom.down
      exact absurd (h₁.symm.trans h₂) nofun⟩
    let s : Join LowEnd.{u} (Fin 1) := .left .unit
    let G := nerveMap (KanExtension.cone (fun k => k = LowEnd.atZero)
      (ComposableArrows.mk₀ LowEnd.unit.{u})) ≫
        nerveMap (Join.inclLeft LowEnd.{u} (Fin 1)) ≫ F
    let K := KanExtension.Below (fun k => k = LowEnd.atZero)
      ((ComposableArrows.mk₀ LowEnd.unit.{u}).obj 0)
    let x₀ : (nerve (Join K (Fin (0 + 1)))) _⦋0⦌ := nerveEquiv.symm (Join.right 0)
    have hG : G ≫ pullback.snd p' (c ≫ v) = SSet.const (nerveEquiv.symm s) :=
      (eq_const_of_isEmpty _).trans (congrArg SSet.const (by
        refine (congrArg (fun φ : nerve (Join K (Fin 1)) ⟶ _ => φ.app _ x₀) (show _ =
          nerveMap (KanExtension.cone (fun k => k = LowEnd.atZero)
            (ComposableArrows.mk₀ LowEnd.unit.{u})) ≫
              nerveMap (Join.inclLeft LowEnd.{u} (Fin 1)) by
            simp only [G, F, Category.assoc]
            erw [pullback.lift_snd, Category.comp_id])).trans ?_
        exact ComposableArrows.ext₀ rfl))
    refine isColimitOver_of_fibre.{0, u} hq hG fun s' φ H hH hH₀ hHp F₁ hF₁ => ?_
    refine isColimitOver_of_isInitialOver ?_
    let y := F₁.app _ x₀
    let x : (nerve (Join LowEnd.{u} (Fin 1))) _⦋0⦌ := nerveEquiv.symm s'
    let Φ := fibreFromPullback (p := p') (c ≫ v) x
    let e := component H x₀
    have hsrc : (pullback p' (c ≫ v)).δ 1 e = G.app _ x₀ := by
      refine (δ_one_component_swap H x₀).trans ?_
      exact congrArg (fun φ => φ.app _ x₀) hH₀
    have htgt : y.1 = (pullback p' (c ≫ v)).δ 0 e := by
      have h' := δ_zero_component ((β_ _ Δ[1]).hom ≫ H) x₀
      rw [← Category.assoc, ← Category.assoc (ι₁ : nerve (Join K (Fin (0 + 1))) ⟶ _)] at h'
      refine (congrArg (fun φ => φ.app _ x₀) hF₁).trans (Eq.trans ?_ ((congrArg (fun φ =>
        (pullback p' (c ≫ v)).δ 0 (SSet.yonedaEquiv (φ ≫ H))) (?_ : lift (𝟙 Δ[1])
          (SSet.const x₀) = _)).trans h').symm)
      · exact congrArg (fun φ => (φ ≫ H).app _ x₀) (by ext d t <;> rfl)
      · ext d t <;> rfl
    have he := (hH x₀).app_of_isPullback sq hpc
    have hinit := hu _ _ (Φ.app _ y) he ?_ ?_
    · intro n σ τ _ hσ₀
      obtain ⟨l, hl, -⟩ := hinit n (σ ≫ Φ) (terminal.from _) (terminal.hom_ext _ _)
        (congrArg (Φ.app _) hσ₀)
      exact ⟨l ≫ fibreToPullback (c ≫ v) x,
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ fibreToPullback (c ≫ v) x) hl)).trans
          ((Category.assoc _ _ _).trans ((congrArg (σ ≫ ·)
            (fibreFromPullback_toPullback _ _)).trans (Category.comp_id _))),
        terminal.hom_ext _ _⟩
    · refine (congrArg (p'.app _) (δ_naturality_apply (pullback.fst p' (c ≫ v)) 1 e)).symm.trans ?_
      rw [hsrc]
      refine (congrArg (fun φ : pullback p' (c ≫ v) ⟶ nerve FinPtd.{u} => φ.app _ (G.app _ x₀))
        pullback.condition).trans ?_
      refine (congrArg ((c ≫ v).app _)
        (congrArg (fun φ : nerve (Join K (Fin 1)) ⟶ _ => φ.app _ x₀) hG)).trans ?_
      exact ComposableArrows.ext₀ rfl
    · change (pullback.fst p' (c ≫ v)).app _ y.1 = _
      rw [htgt]
      exact δ_naturality_apply (pullback.fst p' (c ≫ v)) 0 e
  · let k₀ : ObjectProperty.FullSubcategory (fun k : LowEnd.{u} => k = LowEnd.atZero) :=
      ⟨LowEnd.atZero, rfl⟩
    refine isColimitOver_of_subsingleton k₀ (fun k => ObjectProperty.FullSubcategory.ext k.2)
      (fun k k' => ⟨fun g g' => ObjectProperty.hom_ext _
        (PLift.down_injective (Subsingleton.elim _ _))⟩) ?_
    refine IsCoCartesianEdge.of_isPullback sq (isCoCartesianEdge_of_invStruct _ ?_)
    let ε : ComposableArrows (Join LowEnd.{u} (Fin 1)) 1 :=
      ComposableArrows.mk₁ (Join.edge LowEnd.atZero (0 : Fin 1))
    have e₁ : (pullback.fst p' (c ≫ v)).app _ ((nerveMap (JoinChains.part 0 _) ≫ F).app _
        (nerve.edgeMk (Join.edge k₀ (0 : Fin 1))).edge) =
          (c ≫ nerveMap (isLow FinPtd.semiInert (FinPtd.of 1) (FinPtd.of 0)).ι ≫ pointedExtension
              t).app (op ⦋1⦌) ε := by
      refine (congrArg (fun φ : nerve (Join LowEnd.{u} (Fin 1)) ⟶ X => φ.app (op ⦋1⦌)
        ((nerveMap (JoinChains.part 0 (fun k => k = LowEnd.atZero))).app (op ⦋1⦌)
          (nerve.edgeMk (Join.edge k₀ (0 : Fin 1))).edge)) (pullback.lift_fst _ _ h)).trans ?_
      exact congrArg ((c ≫ nerveMap (isLow FinPtd.semiInert (FinPtd.of 1) (FinPtd.of 0)).ι ≫
          pointedExtension t).app (op ⦋1⦌))
        (ComposableArrows.ext₁ rfl rfl (@Subsingleton.elim _ (subsingleton_cospanHom _ _) _ _))
    rw [e₁]
    refine ⟨(Edge.InvStruct.invStructId (t.app _ (nerveEquiv.symm (toSub FinPtd.semiInert
        (FinPtd.of 1))))).ofEq ?_⟩
    refine (σ_naturality_apply t 0 _).symm.trans (congrArg (t.app _) ?_)
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- A constant family of maps has the value at its vertex as its map. -/
theorem lift_const_uncurry_const {A T : SSet.{u}} (j : T ⟶ (ihom A).obj X) (m : T _⦋0⦌)
    (t : (Δ[0] : SSet.{u}) _⦋0⦌) :
    lift (𝟙 A) (SSet.const t) ≫ MonoidalClosed.uncurry (SSet.const (X := Δ[0]) m ≫ j) =
      (homVertexEquiv A X).symm (j.app _ m) := by
  rw [← homVertexEquiv_symm_app_eq_lift_comp_uncurry]
  exact congrArg (fun v => (homVertexEquiv A X).symm (j.app _ v)) (const_app_zero m t)

/-- **Sections over semi-inert maps with coCartesian images of inert maps are determined at
`{*, 1}`**, when the units are initial. -/
theorem areNaturallyEquivalentOver_semiInert (hp : IsSymmetricMonoidal p)
    (hfin : ∀ x : X _⦋0⦌, p.app _ x = NFin.pt 0 → IsFinalOver p x) (hu : HasInitialUnits p)
    {t t' : nerve (Sub FinPtd.semiInert) ⟶ X} (ht : t ≫ (p : X ⟶ nerve FinPtd.{u}) = nerveMap
        (subIncl FinPtd.semiInert))
    (ht' : t' ≫ (p : X ⟶ nerve FinPtd.{u}) = nerveMap (subIncl FinPtd.semiInert))
    (hI : homVertexEquiv _ X t ∈ cartesianCondition (p : X ⟶ nerve FinPtd.{u})
      (nerveMap (subIncl FinPtd.semiInert)) FinPtd.inertMaps)
    (hI' : homVertexEquiv _ X t' ∈ cartesianCondition (p : X ⟶ nerve FinPtd.{u})
      (nerveMap (subIncl FinPtd.semiInert)) FinPtd.inertMaps)
    {a a' : (fibre (p : X ⟶ nerve FinPtd.{u}) (nerveEquiv.symm (FinPtd.of 1)) : SSet.{u}) _⦋0⦌}
    (ha : a.1 = t.app (op ⦋0⦌) (nerveEquiv.symm (toSub FinPtd.semiInert (FinPtd.of 1))))
    (ha' : a'.1 = t'.app (op ⦋0⦌) (nerveEquiv.symm (toSub FinPtd.semiInert (FinPtd.of 1)))) (e :
        Edge a a')
    (he : IsInvertibleEdge e) : AreNaturallyEquivalentOver p t t' := by
  let p' : X ⟶ nerve FinPtd.{u} := p
  let hP := FinPtd.isPointedPair.{u}
  have hpc : IsCoCartesianFibration p' := hp.isCoCartesianFibration
  have := hpc.1
  have : InnerFibration p := hp.isCoCartesianFibration.1
  have : Quasicategory X := quasicategory_of_innerFibration p
  have hfin' : ∀ x : X _⦋0⦌, p'.app _ x = nerveEquiv.symm (FinPtd.of 0) → IsFinalOver p' x :=
    fun x hx => hfin x hx
  have hcell : HasSegalCells FinPtd.semiInert FinPtd.inertMaps p' (FinPtd.of 1) (FinPtd.of 0) :=
      fun b _ _ => by
    obtain ⟨G, hG, hE⟩ := FinPtd.exists_isAssociatedFunctor_rho hp b
    exact ⟨Fin b.card, inferInstance, FinPtd.rho b.card, G, FinPtd.isCellFamily_rho b,
      FinPtd.inertMaps_rho b.card, hG, hE⟩
  let St := pointedSections FinPtd.semiInert FinPtd.inertMaps p' (FinPtd.of 1)
  let ρ := restrictBottom (O := fun b : Sub FinPtd.semiInert => (subIncl FinPtd.semiInert).obj b =
      (FinPtd.of 1))
    (W := identities (Sub FinPtd.semiInert)) p' (subIncl FinPtd.semiInert) Set.univ
    (cartesianCondition p' (nerveMap (subIncl FinPtd.semiInert)) FinPtd.inertMaps)
  have := quasicategory_fullSections p' (nerveMap (Stage.proj
    (fun b : Sub FinPtd.semiInert => (subIncl FinPtd.semiInert).obj b = (FinPtd.of 1)) (identities
        (Sub FinPtd.semiInert)) ⋙ subIncl FinPtd.semiInert))
    (stageCondition Set.univ (cartesianCondition p' (nerveMap (subIncl FinPtd.semiInert))
        FinPtd.inertMaps))
  have := quasicategory_fullSections p' (nerveMap (bottomProj FinPtd.semiInert (FinPtd.of 1) ⋙
      subIncl FinPtd.semiInert)) Set.univ
  have : Quasicategory (fibre p' (nerveEquiv.symm (FinPtd.of 1)) : SSet.{u}) := quasicategory_fibre
      _ _
  obtain ⟨f, hf⟩ := hP.exists_iso_fibre (p := p')
  have key : ∀ (s : nerve (Sub FinPtd.semiInert) ⟶ X), s ≫ p' = nerveMap (subIncl FinPtd.semiInert)
      →
      homVertexEquiv _ X s ∈ cartesianCondition p' (nerveMap (subIncl FinPtd.semiInert))
          FinPtd.inertMaps →
      ∀ b : (fibre p' (nerveEquiv.symm (FinPtd.of 1)) : SSet.{u}) _⦋0⦌,
        b.1 = s.app (op ⦋0⦌) (nerveEquiv.symm (toSub FinPtd.semiInert (FinPtd.of 1))) →
        ∃ m : (St : SSet.{u}) _⦋0⦌, IsInitialOver ρ m ∧
          (homVertexEquiv _ X).symm m.1 = pointedExtension s ∧ f.inv.app _ b = ρ.app _ m := by
    intro s hs hsI b hb
    have hsp : pointedExtension s ≫ p' = nerveMap (pointedProj FinPtd.semiInert (FinPtd.of 1)) := by
      rw [Category.assoc, hs]; rfl
    have htop : nerveMap (Stage.top (fun b : Sub FinPtd.semiInert => (subIncl FinPtd.semiInert).obj
        b = (FinPtd.of 1))
        (identities (Sub FinPtd.semiInert))) ≫ pointedExtension s = s :=
      (Category.assoc _ _ _).symm.trans (Category.id_comp s)
    obtain ⟨m, hm⟩ := exists_pointedSections_vertex hpc (pointedExtension s) hsp
      (htop.symm ▸ hsI)
    refine ⟨m, hP.isInitialOver_restrictBottom hfin' m
      (isInitialOver_restrictToLow hP hpc hfin' hcell m) ?_, hm, ?_⟩
    · refine (congrArg (hP.IsFreeOnCospan p' (nerveMap (lowProj FinPtd.semiInert (FinPtd.of 1)
        (FinPtd.of 0)))) ?_).mpr
        (isFreeOnCospan_pointedExtension hp hu s)
      exact (homVertexEquiv_symm_pre_app (nerveMap (isLow FinPtd.semiInert (FinPtd.of 1) (FinPtd.of
          0)).ι) m.1).trans
        (congrArg (nerveMap (isLow FinPtd.semiInert (FinPtd.of 1) (FinPtd.of 0)).ι ≫ ·) hm)
    · have e₁ : f.hom.app _ (ρ.app _ m) = b := by
        refine Subtype.ext (Eq.trans ?_ hb.symm)
        refine (congrArg (fun φ => φ.app _ (ρ.app _ m)) hf).trans ?_
        let bot : nerve (Stage.Bottom (fun b : Sub FinPtd.semiInert => (subIncl
            FinPtd.semiInert).obj b = (FinPtd.of 1))
            (identities (Sub FinPtd.semiInert))) ⟶ nerve (Pointed FinPtd.semiInert (FinPtd.of 1)) :=
          nerveMap (Stage.bottom _ _)
        have hρv : (ρ.app _ m).1 = homVertexEquiv _ X (bot ≫ pointedExtension s) :=
          (Equiv.symm_apply_eq _).1 ((homVertexEquiv_symm_pre_app bot m.1).trans
            (congrArg (bot ≫ ·) hm))
        change (evalVertex X _).app _ (ρ.app _ m).1 = _
        rw [hρv]
        exact (evalVertex_homVertexEquiv _ _).trans (congrArg (s.app _) (ComposableArrows.ext₀ rfl))
      rw [← e₁]
      exact congrArg (fun φ => φ.app _ (ρ.app _ m)) f.hom_inv_id
  obtain ⟨m, hmi, hm, hρ⟩ := key t ht hI a ha
  obtain ⟨m', hmi', hm', hρ'⟩ := key t' ht' hI' a' ha'
  obtain ⟨I⟩ := (he.map f.inv).nonempty_invStruct
  obtain ⟨E, -, hE⟩ := hmi.exists_invertible_lift hmi' ((e.map f.inv).ofEq hρ hρ') (I.ofEq rfl)
  -- the part at time `1`
  let top := nerveMap
    (Stage.top (fun b : Sub FinPtd.semiInert => (subIncl FinPtd.semiInert).obj b = (FinPtd.of 1))
        (identities (Sub FinPtd.semiInert)))
  let j : (St : SSet.{u}) ⟶ (ihom (nerve (Sub FinPtd.semiInert))).obj X :=
    St.ι ≫ (MonoidalClosed.pre top).app X
  have hj : j ≫ (ihom _).map p =
      SSet.const (homVertexEquiv _ NFin.{u} (nerveMap (subIncl FinPtd.semiInert))) := by
    rw [Category.assoc, ← (MonoidalClosed.pre top).naturality, ← Category.assoc,
      show St.ι ≫ (ihom _).map p = SSet.const (homVertexEquiv _ NFin.{u}
          (nerveMap (pointedProj FinPtd.semiInert (FinPtd.of 1)))) from by
        rw [← Subcomplex.homOfLE_ι (inf_le_left : St ≤ sections p' _), Category.assoc]
        exact (congrArg (_ ≫ ·) (fibre_ι_comp _ _)).trans (comp_const _ _),
      const_comp]
    exact congrArg SSet.const ((homVertexEquiv _ NFin.{u}).symm.injective (by
      rw [homVertexEquiv_symm_pre_app]
      exact ((congrArg (top ≫ ·) (Equiv.symm_apply_apply (homVertexEquiv _ _) _)).trans
        (show top ≫ nerveMap (pointedProj FinPtd.semiInert (FinPtd.of 1)) = nerveMap (subIncl
            FinPtd.semiInert) from rfl)).trans
          (Equiv.symm_apply_apply _ _).symm))
  have hn := (areNaturallyEquivalentOver_uncurry (q := p) j _ hj
    (areNaturallyEquivalent_const_of_edge (P := (Δ[0] : SSet.{u})) E
      (isInvertibleEdge_of_invStruct (hE.some.ofEq rfl)))).precomp_of_quasicategory
        (lift (𝟙 (nerve (Sub FinPtd.semiInert))) (SSet.const (stdSimplex.obj₀Equiv.symm 0)))
  have hv : ∀ (m : (St : SSet.{u}) _⦋0⦌) (s : nerve (Sub FinPtd.semiInert) ⟶ X),
      (homVertexEquiv _ X).symm m.1 = pointedExtension s →
      lift (𝟙 (nerve (Sub FinPtd.semiInert))) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
        MonoidalClosed.uncurry (SSet.const (X := Δ[0]) m ≫ j) = s := fun m s hm => by
    refine (lift_const_uncurry_const j m _).trans ((homVertexEquiv_symm_pre_app top m.1).trans ?_)
    rw [hm]
    exact (Category.assoc _ _ _).symm.trans (Category.id_comp s)
  rwa [hv m t hm, hv m' t' hm'] at hn

end FieldTheoryResults.DefectTriple

end
