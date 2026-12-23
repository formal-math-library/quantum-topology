import Canon.InfinityCat.LeftModules
import Canon.Bridge.Proofs.InfinityCat.SectionKan.Adjunction
import Canon.Lemmas.InfinityCat.AdjunctionComposition
import Canon.Lemmas.InfinityCat.DeltaArrow
import Canon.Lemmas.InfinityCat.Monadicity.Transfer
import Canon.Lemmas.InfinityCat.SectionKan.LastVertexChart
import Canon.Lemmas.InfinityCat.PullbackHomotopyIndex
import Canon.Lemmas.InfinityCat.SectionKan.FreeFamily
import Canon.Lemmas.InfinityCat.SectionKan.FreeInitial
import Canon.Lemmas.InfinityCat.SectionKan.ModuleEnds
import Canon.Lemmas.InfinityCat.SectionKan.ModuleSections
import Canon.Lemmas.InfinityCat.SectionKan.PointSections
import Canon.Lemmas.InfinityCat.SectionKan.StageReflection
import Canon.Lemmas.InfinityCat.SectionKan.TensoringFamily

/-!
# Free modules

Let `r : M ⟶ A` be left tensored over `p` and `a` an algebra.  The free family over the stage of
the maps that keep the last vertex gives, to each object of the underlying infinity-category, a
module that is initial among the sections over the stage with that value at the point.  So the
forgetful map of modules has a left adjoint, and that left adjoint followed by the forgetful map
is tensoring with `a` (Lurie, *Higher algebra*, Corollary 4.2.4.8).

## Main results

* `InfinityCat.SectionKan.exists_free_sections`: the free sections over the stage.
* `InfinityCat.SectionKan.exists_adjunction_leftModulesForget`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.SectionKan

open LastVertexStage

variable {A M : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}

/-- The condition on a section over the stage to restrict to a module. -/
def freeStageCondition (p : A ⟶ NDelta.{u} 1) (r : M ⟶ A) :
    Set (((ihom (nerve Cyl.{u})).obj M) _⦋0⦌) :=
  {s | ((MonoidalClosed.pre (nerveMap (Stage.top _ _))).app M).app _ s ∈ moduleCondition p r}

/-- **Free sections.**  The free family as a family of sections over the stage that restrict to
modules: each is initial over evaluation at the point, and the edges over inert maps at time `0`
and along the counit are coCartesian. -/
theorem exists_free_sections (hr : IsLeftTensored p r) (α : NDelta.{u} 1 ⟶ A)
    (hα : IsDeltaAlg (𝟙 (NDelta.{u} 1)) p α) :
    let C : SSet.{u} := fibre r (α.app _ (NDelta.pt fun _ : Fin 1 => ⦋0⦌))
    let St := fullSections r (nerveMap (Stage.proj _ _) ≫ α) (freeStageCondition p r)
    let k : (nerve Cyl.{u}) _⦋0⦌ := nerveEquiv.symm (incl.obj point)
    ∃ (L : nerve Cyl.{u} ⊗ C ⟶ M) (Lsec : C ⟶ (St : SSet.{u})) (ρ : (St : SSet.{u}) ⟶ C),
      L ≫ r = fst _ _ ≫ nerveMap (Stage.proj _ _) ≫ α ∧
      MonoidalClosed.uncurry (Lsec ≫ St.ι) = L ∧
      ρ ≫ (fibre r (α.app _ (NDelta.pt fun _ : Fin 1 => ⦋0⦌))).ι = St.ι ≫ evalVertex M k ∧
      Lsec ≫ ρ = 𝟙 C ∧ (∀ x : C _⦋0⦌, IsInitialOver ρ (Lsec.app _ x)) ∧
      lift (SSet.const k) (𝟙 C) ≫ L = (fibre r (α.app _ (NDelta.pt fun _ : Fin 1 => ⦋0⦌))).ι ∧
      (∀ (e : (nerve Bot.{u}) _⦋1⦌) (x : C _⦋0⦌),
        IsCoCartesianEdge p ((nerveMap base.{u} ≫ α).app _ e) →
          IsCoCartesianEdge (r ≫ p) (L.app _ ((nerveMap incl).app _ e, C.σ 0 x))) ∧
      ∀ (b : Cyl.{u}) (x : C _⦋0⦌), IsCoCartesianEdge (r ≫ p)
        (L.app _ ((nerve.edgeMk (counit.app b)).edge, C.σ 0 x)) := by
  intro C St k
  have := hr.innerFibration
  have hαp : α ≫ p = 𝟙 _ := hα.1
  have hαi : ∀ e, NDelta.IsInertEdge e → IsCoCartesianEdge p (α.app _ e) := fun e he =>
    hα.2 e (isCoCartesianEdge_id _) he
  let top : NDelta.{u} 1 ⟶ nerve Cyl.{u} := nerveMap (Stage.top _ _)
  obtain ⟨G, hGs, hGpt, hG, hGc⟩ := exists_lastVertexChart hr α hαp
  obtain ⟨L, hL, hLG, hcounit, htop⟩ := exists_free_family hr α hαi (G ≫ pullback.fst _ _)
    (by rw [Category.assoc, pullback.condition, reassoc_of% hGs]) hGc
  obtain ⟨g₀, hg₀⟩ := exists_hom_sections L hL
  let g₁ : C ⟶ (ihom (nerve Cyl.{u})).obj M :=
    g₀ ≫ (sections r (nerveMap (Stage.proj _ _) ≫ α)).ι
  have hval : ∀ x : C _⦋0⦌, (homVertexEquiv _ M).symm (g₁.app _ x) =
      lift (𝟙 _) (SSet.const x) ≫ L := fun x =>
    (homVertexEquiv_symm_app_eq_lift_comp_uncurry g₁ x).trans (congrArg (_ ≫ ·) hg₀)
  have hrange : Subcomplex.range g₁ ≤ St := le_inf
    (by rintro d _ ⟨x, rfl⟩; exact (g₀.app d x).2)
    (range_le_fullSubcomplex _ fun x e he => by
      erw [homVertexEquiv_symm_pre_app, hval]
      exact cast (congrArg (fun y => IsCoCartesianEdge (r ≫ p) (L.app _ (top.app _ e, y)))
        (const_app_one x (top.app _ e)).symm) (htop e he x))
  let Lsec : C ⟶ (St : SSet.{u}) := Subcomplex.lift g₁ hrange
  have hLsec : Lsec ≫ St.ι = g₁ := Subcomplex.lift_ι _ _
  let ρ : (St : SSet.{u}) ⟶ C := Subcomplex.lift (St.ι ≫ evalVertex M k)
    (range_evalVertex_le r (nerveMap (Stage.proj _ _) ≫ α) k inf_le_left)
  have hρ : ρ ≫ (fibre r _).ι = St.ι ≫ evalVertex M k := Subcomplex.lift_ι _ _
  have hk : lift (SSet.const k) (𝟙 C) ≫ L = (fibre r _).ι := by
    rw [← hGpt, ← hLG, lift_whiskerRight_assoc]
    exact congrArg (fun φ : C ⟶ nerve Cyl.{u} => lift φ (𝟙 C) ≫ L)
      ((SSet.const_comp (nerveEquiv.symm point : (nerve Bot.{u}) _⦋0⦌) (nerveMap incl)).trans
        (congrArg SSet.const (ComposableArrows.ext₀ rfl))).symm
  refine ⟨L, Lsec, ρ, hL, ?_, hρ, ?_, fun x => ?_, hk, fun e x he => ?_,
    fun b x => (hcounit b x).2⟩
  · rw [hLsec]
    exact hg₀
  · rw [← cancel_mono (fibre r (α.app _ (NDelta.pt fun _ : Fin 1 => ⦋0⦌))).ι, Category.assoc, hρ,
      reassoc_of% hLsec, comp_evalVertex, show MonoidalClosed.uncurry g₁ = L from hg₀, hk,
      Category.id_comp]
  · exact isInitialOver_freeFamily α L (fun b y => (hcounit b y).1) G hGs hLG.symm hG
      (freeStageCondition p r) ρ hρ x _ (hval x)
  · have h := hGc e x he
    rwa [← hLG] at h

/-- **Free modules.** -/
theorem exists_adjunction_leftModulesForget (hr : IsLeftTensored p r)
    (a : (algebraObjects p) _⦋0⦌) (hX : Quasicategory (leftModulesOver p r a : SSet.{u}))
    (hM' : Quasicategory (tensoredUnderlying p r : SSet.{u})) :
    ∃ F : (⟨_, hM'⟩ : SSet.QCat.{u}) ⟶ ⟨_, hX⟩,
      Nonempty (InfinityCat.Adjunction F (ObjectProperty.homMk (leftModulesForget p r a))) ∧
        IsTensoringBy p r a (F.hom ≫ leftModulesForget p r a) := by
  have := hr.innerFibration
  let α : NDelta.{u} 1 ⟶ A := (homVertexEquiv (NDelta.{u} 1) A).symm a.1
  let v : (NDelta.{u} 1) _⦋0⦌ := NDelta.pt fun _ : Fin 1 => ⦋0⦌
  have hαalg : IsDeltaAlg (𝟙 (NDelta.{u} 1)) p α := (vertex_mem_fullSubcomplex_iff _).1 a.2.2
  have hαp : α ≫ p = 𝟙 _ := hαalg.1
  have hαi : ∀ e, NDelta.IsInertEdge e → IsCoCartesianEdge p (α.app _ e) := fun e he =>
    hαalg.2 e (isCoCartesianEdge_id _) he
  let C : SSet.{u} := fibre r (α.app _ v)
  have : Quasicategory C := quasicategory_fibre r _
  obtain ⟨L, Lsec, ρ, hL, hLsec, hρ, hρL, hinit, hk, hbot, hcounit⟩ :=
    exists_free_sections hr α hαalg
  -- the sections over the stage
  let top : NDelta.{u} 1 ⟶ nerve Cyl.{u} := nerveMap (Stage.top _ _)
  let w : nerve Cyl.{u} ⟶ NDelta.{u} 1 := nerveMap (Stage.proj _ _)
  obtain ⟨j, rr, T, hj, hrr, hrj, hT₀, hT₁, hTj, hrT, -⟩ :=
    exists_stageReflection r α (moduleCondition p r) (freeStageCondition p r) (fun _ hs _ => hs)
      (fun s hs _ e he => by
        erw [homVertexEquiv_symm_pre_app, homVertexEquiv_symm_pre_app]
        exact hs e he)
  let St : ((ihom (nerve Cyl.{u})).obj M).Subcomplex :=
    fullSections r (nerveMap (Stage.proj _ _) ≫ α) (freeStageCondition p r)
  have : Quasicategory (St : SSet.{u}) := quasicategory_fullSections r _ _
  have hev : ∀ {T' : SSet.{u}} (i : T' ⟶ C) (b : (nerve Cyl.{u}) _⦋0⦌),
      i ≫ Lsec ≫ St.ι ≫ evalVertex M b = i ≫ lift (SSet.const b) (𝟙 _) ≫ L := fun i b =>
    congrArg (i ≫ ·) (((Category.assoc _ _ _).symm.trans (comp_evalVertex _ b)).trans
      (congrArg (_ ≫ ·) hLsec))
  -- the adjunctions
  let Mod : ((ihom (NDelta.{u} 1)).obj M).Subcomplex := fullSections r α (moduleCondition p r)
  have hMod : Quasicategory (Mod : SSet.{u}) := quasicategory_fullSections r _ _
  obtain ⟨adj₁⟩ := nonempty_adjunction_of_initial_section (A := ⟨C, inferInstance⟩)
    (B := ⟨_, hMod⟩) ρ j rr T Lsec hρL hinit hrj hT₀ hT₁ hTj hrT
  obtain ⟨iso, -, hiso⟩ := exists_iso_leftModulesOver r a
  let eF : (⟨_, hMod⟩ : SSet.QCat.{u}) ⟶ ⟨_, hX⟩ := ObjectProperty.homMk iso.hom
  let eG : (⟨_, hX⟩ : SSet.QCat.{u}) ⟶ ⟨_, hMod⟩ := ObjectProperty.homMk iso.inv
  let adj₂ := Adjunction.ofIso eF eG iso.hom_inv_id iso.inv_hom_id
  have hαv : p.app _ (α.app _ v) = v := congrArg (fun φ => φ.app _ v) hαp
  obtain ⟨j₀, hj₀, hj₀e⟩ := hr.exists_isEquivalence_fibre hαv
  obtain ⟨g, hg, -, hgj⟩ := exists_leftAdjoint_inverse (A := ⟨C, inferInstance⟩)
    (B := ⟨_, hM'⟩) (e := ObjectProperty.homMk j₀) hj₀e
  obtain ⟨adj₀⟩ := (Adjunction.nonempty_iff_bicategory _ _).2 hg
  obtain ⟨adj₀₁⟩ := Adjunction.nonempty_comp adj₀ adj₁
  obtain ⟨adj⟩ := Adjunction.nonempty_comp adj₀₁ adj₂
  have hforget : iso.inv ≫ (rr ≫ ρ) ≫ j₀ = leftModulesForget p r a := by
    rw [Iso.inv_comp_eq, ← cancel_mono (tensoredUnderlying p r).ι]
    refine Eq.trans ?_ hiso.symm
    erw [Category.assoc, Category.assoc, hj₀, hρ, reassoc_of% hrr, pre_evalVertex]
    rfl
  refine ⟨_, ⟨cast (congrArg (InfinityCat.Adjunction _) (ObjectProperty.hom_ext _ hforget)) adj⟩,
    ?_⟩
  -- tensoring
  let b₁ : Bot.{u} := atBot (op (DeltaN.addMarked.obj DeltaN.point))
  have he₀ : w.app _ (nerve.edgeMk (incl.map (toPoint.app b₁))).edge =
      (NDelta.edgeOf (SimplexCategory.δ (0 : Fin 2))).edge := by
    refine (nerveMap_app_mk₁ _ _).trans (congrArg (fun h => (nerve.edgeMk h).edge)
      (Quiver.Hom.unop_inj (funext fun _ => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun i => ?_)))))
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    rfl
  have hfar : ((g.hom ≫ Lsec ≫ j) ≫ iso.hom ≫ leftModulesForget p r a) ≫
      (tensoredUnderlying p r).ι = lift (SSet.const (top.app _ v)) (𝟙 _) ≫
        nerve Cyl.{u} ◁ g.hom ≫ L := by
    rw [Category.assoc]
    refine (congrArg ((g.hom ≫ Lsec ≫ j) ≫ ·) hiso).trans ?_
    have e : j ≫ Mod.ι ≫ evalVertex M v = St.ι ≫ evalVertex M (top.app _ v) :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ evalVertex M v) hj).trans
        ((Category.assoc _ _ _).trans (congrArg (St.ι ≫ ·) (pre_evalVertex _ _))))
    refine (Category.assoc _ _ _).trans ((congrArg (g.hom ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (Lsec ≫ ·) e))).trans ((hev g.hom _).trans ?_))
    rw [lift_whiskerLeft_assoc, comp_lift_assoc, comp_const, Category.comp_id, Category.id_comp]
  refine isTensoringBy_of_family hr a w (nerve Cyl.{u} ◁ g.hom ≫ L)
    (U := g.hom ≫ j₀) ?_
    (nerve.edgeMk (incl.map (toPoint.app b₁)))
    (nerve.edgeMk (counit.app ((Stage.top _ _).obj (op DeltaN.point))))
    ?_ ?_ (fun x => ?_) (fun x => ?_) ?_ ?_ hgj
  · rw [Category.assoc, hL, whiskerLeft_fst_assoc]
    rfl
  · exact he₀
  · refine (nerveMap_app_mk₁ _ _).trans (congrArg (fun h => (nerve.edgeMk h).edge)
      (Quiver.Hom.unop_inj (funext fun _ => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun i => ?_)))))
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    rfl
  · have h := hbot (nerve.edgeMk (toPoint.app b₁)).edge (g.hom.app _ x) (hαi _
      (cast (congrArg NDelta.IsInertEdge
          ((congrArg (w.app _) (nerveMap_app_mk₁ incl _)).trans he₀).symm)
        fun _ => DeltaArrow.isInertMap_δ_zero.1))
    refine cast (congrArg (IsCoCartesianEdge (r ≫ p)) (congrArg (L.app _) (Prod.ext ?_ ?_))) h
    · exact nerveMap_app_mk₁ incl _
    · exact (NatTrans.naturality_apply g.hom _ _).symm
  · exact cast (congrArg (fun y => IsCoCartesianEdge (r ≫ p) (L.app _
      ((nerve.edgeMk (counit.app ((Stage.top _ _).obj (op DeltaN.point)))).edge, y)))
        (NatTrans.naturality_apply g.hom (SimplexCategory.σ (0 : Fin 1)).op x).symm)
      (hcounit ((Stage.top _ _).obj (op DeltaN.point)) (g.hom.app _ x))
  · rw [Category.assoc, hj₀, ← hk, lift_whiskerLeft_assoc, comp_lift_assoc]
    erw [comp_const, Category.comp_id]
    rfl
  · exact hfar

end InfinityCat.SectionKan
