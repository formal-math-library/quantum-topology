/-
Sections free along the counits of a coreflection onto a wide subcategory.
-/
import Canon.Bridge.Proofs.InfinityCat.SectionKan.UnitAtVertex
import Canon.Lemmas.InfinityCat.CoCartesianInvertible
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.EvalAtEdge
import Canon.Lemmas.InfinityCat.InitialOverEdge
import Canon.Lemmas.InfinityCat.Monadicity.UniversalArrowInvertible
import Canon.Lemmas.InfinityCat.SectionKan.Extension
import Canon.Lemmas.InfinityCat.SectionKan.StageComponents
import Canon.Lemmas.InfinityCat.SectionKan.StageReflection
import Canon.Lemmas.InfinityCat.UniversalArrowHomotopyClasses
import Canon.Lemmas.InfinityCat.UniversalArrowIsomorphism
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Free.TerminalLeg

/-!
# Free sections along the counits of a wide coreflection

Let every arrow into an object `b` factor through one arrow `ε b : R b ⟶ b` by a unique arrow of a
wide subcategory `W`.  Then a map from a section on `W` to the restriction of a section is
universal as soon as, at every object, its component at `R b` followed by the section at `ε b` is
coCartesian: the value of the free section at `b` is the pushforward of the value at `R b`, the
colimit over the objects of `W` over `b` (Lurie, *Higher topos theory*, Proposition 4.3.2.15; for
free modules *Higher algebra*, Proposition 4.2.4.2).

## Main definitions and results

* `FieldTheoryResults.DefectTriple.restrictWide`: restriction of sections to a wide subcategory.
* `FieldTheoryResults.DefectTriple.HasCoCartesianCounits`
* `FieldTheoryResults.DefectTriple.exists_isUniversalArrow_restrictWide`
* `FieldTheoryResults.DefectTriple.isUniversalArrow_restrictWide`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat InfinityCat.SectionKan
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {B D : Type u} [Category.{0} B] [Category.{0} D] (W : MorphismProperty B)
  [W.IsMultiplicative] {X : SSet.{u}} (p : X ⟶ nerve D) (G : B ⥤ D)

/-- The wide subcategory, as the bottom of its stage. -/
abbrev WidePart : Type u :=
  Stage.Bottom (fun _ : B => True) W

/-- Its inclusion. -/
abbrev widePartInclusion : WidePart W ⥤ B :=
  Stage.bottom _ W ⋙ Stage.proj _ W

/-- An object in the wide subcategory. -/
abbrev widePoint (b : B) : WidePart W :=
  ⟨⟨b, 0, fun _ => trivial⟩, rfl⟩

/-- All sections over the category. -/
abbrev baseSections : ((ihom (nerve B)).obj X).Subcomplex :=
  fullSections p (nerveMap G) Set.univ

/-- All sections over the wide subcategory. -/
abbrev widePartSections : ((ihom (nerve (WidePart W))).obj X).Subcomplex :=
  fullSections p (nerveMap (Stage.bottom _ W ⋙ Stage.proj (fun _ => True) W ⋙ G)) Set.univ

/-- Restriction of sections to the wide subcategory. -/
def restrictWide : (baseSections p G : SSet.{u}) ⟶ (widePartSections W p G : SSet.{u}) :=
  SectionKan.restrict (nerveMap (widePartInclusion W)) rfl fun _ _ _ => trivial

variable {W p G}

/-- The value of a section at an object. -/
abbrev baseValue (b : B) : (baseSections p G : SSet.{u}) ⟶ X :=
  (baseSections p G).ι ≫ evalVertex X (nerveEquiv.symm b : (nerve B) _⦋0⦌)

/-- The value of a section on the wide subcategory at an object. -/
abbrev wideValue (b : B) : (widePartSections W p G : SSet.{u}) ⟶ X :=
  (widePartSections W p G).ι ≫
    evalVertex X (nerveEquiv.symm (widePoint W b) : (nerve (WidePart W)) _⦋0⦌)

/-- Restriction keeps the values. -/
theorem restrictWide_wideValue (b : B) :
    restrictWide W p G ≫ wideValue b = baseValue b := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ evalVertex X _) (restrict_ι _ _ _)).trans
    ((Category.assoc _ _ _).trans (congrArg ((baseSections p G).ι ≫ ·) ?_)))
  exact (pre_evalVertex _ _).trans (congrArg (evalVertex X) (ComposableArrows.ext₀ rfl))

variable {R : B → B} (ε : ∀ b, R b ⟶ b)

/-- The components of a map followed by the counits are coCartesian. -/
def HasCoCartesianCounits {a : (widePartSections W p G : SSet.{u}) _⦋0⦌}
    {d : (baseSections p G : SSet.{u}) _⦋0⦌} (e : Edge a ((restrictWide W p G).app _ d)) : Prop :=
  ∀ b, ∃ σ : X _⦋2⦌, X.δ 2 σ = (wideValue (R b)).app _ e.edge ∧
    X.δ 0 σ = ((homVertexEquiv (nerve B) X).symm d.1).app (op ⦋1⦌) (ComposableArrows.mk₁ (ε b)) ∧
    IsCoCartesianEdge p (X.δ 1 σ)

variable {ε}

/-- The object `R b` with its counit is final below `b`. -/
def isTerminalWidePoint (hε : ∀ {a b : B} (f : a ⟶ b), ∃! g, W g ∧ g ≫ ε b = f)
    {b : Stage (fun _ : B => True) W} (hb : b.time = 1) :
    IsTerminal (CostructuredArrow.mk (S := Stage.bottom (fun _ : B => True) W)
      (Y := widePoint W (R b.obj))
      (⟨ε b.obj, hb ▸ Fin.zero_le _, fun h => absurd (hb ▸ h) (by decide)⟩ : (_ : Stage _ W) ⟶ b) :
        KanExtension.Below (Stage.IsBottom (fun _ : B => True) W) b) :=
  IsTerminal.ofUniqueHom
    (fun k => CostructuredArrow.homMk
      (ObjectProperty.homMk ⟨(hε k.hom.1).choose,
        (le_of_eq k.left.property).trans (Fin.zero_le _),
        fun _ => (hε k.hom.1).choose_spec.1.1⟩)
      (Subtype.ext (hε k.hom.1).choose_spec.1.2))
    fun k m => CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ (Subtype.ext
      ((hε k.hom.1).choose_spec.2 m.left.hom.1
        ⟨m.left.hom.2.2 rfl, congrArg Subtype.val (CostructuredArrow.w m)⟩)))

variable (W p G) in
/-- The reflection of the stage onto its end, with the maps to the base named by composites. -/
theorem exists_wideStageReflection :
    ∃ (j : (stageSections (O := fun _ => True) (W := W) p G Set.univ Set.univ : SSet.{u}) ⟶
        (baseSections p G : SSet.{u}))
      (r : (baseSections p G : SSet.{u}) ⟶
        (stageSections (O := fun _ => True) (W := W) p G Set.univ Set.univ : SSet.{u}))
      (T : (stageSections (O := fun _ => True) (W := W) p G Set.univ Set.univ : SSet.{u}) ⊗ Δ[1] ⟶
        (stageSections (O := fun _ => True) (W := W) p G Set.univ Set.univ : SSet.{u})),
      j ≫ (baseSections p G).ι =
          (stageSections (O := fun _ => True) (W := W) p G Set.univ Set.univ).ι ≫
            (MonoidalClosed.pre (nerveMap (Stage.top _ W))).app X ∧
        r ≫ restrictBottom p G Set.univ Set.univ = restrictWide W p G ∧
        r ≫ j = 𝟙 _ ∧ ι₀ ≫ T = 𝟙 _ ∧ ι₁ ≫ T = j ≫ r ∧ T ≫ j = fst _ _ ≫ j ∧
          r ▷ Δ[1] ≫ T = fst _ _ ≫ r ∧
        MonoidalClosed.uncurry
            (T ≫ (stageSections (O := fun _ => True) (W := W) p G Set.univ Set.univ).ι) =
          lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫
              HigherCat.nerveHomotopyMap (Stage.toTop _ W)) (snd _ _ ≫ fst _ _) ≫
            MonoidalClosed.uncurry
              (stageSections (O := fun _ => True) (W := W) p G Set.univ Set.univ).ι := by
  let Q : Set (((ihom (nerve (Stage (fun _ : B => True) W))).obj X) _⦋0⦌) :=
    stageCondition Set.univ Set.univ
  have key : ∀ v : nerve (Stage (fun _ : B => True) W) ⟶ nerve D,
      nerveMap (Stage.proj _ W) ≫ nerveMap G = v →
      ∃ (j : (fullSections p v Q : SSet.{u}) ⟶ (baseSections p G : SSet.{u}))
        (r : (baseSections p G : SSet.{u}) ⟶ (fullSections p v Q : SSet.{u}))
        (T : (fullSections p v Q : SSet.{u}) ⊗ Δ[1] ⟶ (fullSections p v Q : SSet.{u})),
        j ≫ (baseSections p G).ι = (fullSections p v Q).ι ≫
            (MonoidalClosed.pre (nerveMap (Stage.top _ W))).app X ∧
          r ≫ (fullSections p v Q).ι = (baseSections p G).ι ≫
            (MonoidalClosed.pre (nerveMap (Stage.proj _ W))).app X ∧
          r ≫ j = 𝟙 _ ∧ ι₀ ≫ T = 𝟙 _ ∧ ι₁ ≫ T = j ≫ r ∧ T ≫ j = fst _ _ ≫ j ∧
            r ▷ Δ[1] ≫ T = fst _ _ ≫ r ∧
          MonoidalClosed.uncurry (T ≫ (fullSections p v Q).ι) =
            lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫
                HigherCat.nerveHomotopyMap (Stage.toTop _ W)) (snd _ _ ≫ fst _ _) ≫
              MonoidalClosed.uncurry (fullSections p v Q).ι := fun v hv => by
    subst hv
    exact exists_stageReflection (O := fun _ : B => True) (W := W) p (nerveMap G) Set.univ
      (stageCondition Set.univ Set.univ) (fun _ _ _ => trivial) (fun _ _ _ => ⟨trivial, trivial⟩)
  obtain ⟨j, r, T, hjι, hrι, h⟩ := key (nerveMap (Stage.proj _ W ⋙ G)) rfl
  refine ⟨j, r, T, hjι, ?_, h⟩
  refine (cancel_mono (widePartSections W p G).ι).1 ?_
  refine (Category.assoc _ _ _).trans ((congrArg (r ≫ ·) (restrict_ι _ _ _)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hrι).trans
    ((Category.assoc _ _ _).trans (Eq.trans ?_ (restrict_ι _ _ _).symm)))
  have hcomp : ∀ {K K' K'' : SSet.{u}} (b : K ⟶ K') (c : K' ⟶ K''),
      (MonoidalClosed.pre c).app X ≫ (MonoidalClosed.pre b).app X =
        (MonoidalClosed.pre (b ≫ c)).app X := fun b c => by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map]
  exact congrArg ((baseSections p G).ι ≫ ·) (hcomp _ _)

/-- The arrow from time `0` onto an object at time `1` by its counit. -/
abbrev counitArrow (ε : ∀ b, R b ⟶ b) (b : B) :
    (⟨R b, 0, fun _ => trivial⟩ : Stage (fun _ : B => True) W) ⟶ (Stage.top _ W).obj b :=
  ⟨ε b, Fin.zero_le _, fun h => absurd h (show (1 : Fin 2) ≠ 0 by decide)⟩

/-- In an extension from time `0` by colimit cones the counits are coCartesian. -/
theorem isCoCartesianEdge_counitArrow [InnerFibration p]
    (hε : ∀ {a b : B} (f : a ⟶ b), ∃! g, W g ∧ g ≫ ε b = f) (b : B)
    (t : nerve (Stage (fun _ : B => True) W) ⟶ X)
    (ht : NerveCone.IsColimitOver p (nerveMap (KanExtension.cone (Stage.IsBottom _ W)
      (ComposableArrows.mk₀ ((Stage.top (fun _ : B => True) W).obj b))) ≫ t)) :
    IsCoCartesianEdge p (t.app (op ⦋1⦌) (ComposableArrows.mk₁ (counitArrow ε b))) := by
  have h := isCoCartesianEdge_leg (isTerminalWidePoint hε
    (rfl : ((Stage.top (fun _ : B => True) W).obj b).time = 1)) ht
  refine (congrArg (fun z => IsCoCartesianEdge p (t.app _ z)) ?_).mp h
  refine (nerveMap_app_mk₁ _ _).trans ?_
  refine ComposableArrows.ext₁ rfl rfl (Stage.hom_ext ?_)
  change ε b ≫ 𝟙 b = 𝟙 (R b) ≫ ε b ≫ 𝟙 b
  simp

/-- An edge with its ends replaced by equal ones. -/
theorem edge_ofEq {Y : SSet.{u}} {x y x' y' : Y _⦋0⦌} (e : Edge x y) (h₀ : x = x') (h₁ : y = y') :
    (e.ofEq h₀ h₁).edge = e.edge :=
  rfl

/-- **Every section on the wide subcategory has a universal arrow with coCartesian counits.** -/
theorem exists_isUniversalArrow_restrictWide (hp : IsCoCartesianFibration p)
    (hε : ∀ {a b : B} (f : a ⟶ b), ∃! g, W g ∧ g ≫ ε b = f)
    (a : (widePartSections W p G : SSet.{u}) _⦋0⦌) :
    ∃ (d : (baseSections p G : SSet.{u}) _⦋0⦌) (e : Edge a ((restrictWide W p G).app _ d)),
      IsUniversalArrow (restrictWide W p G) e ∧ HasCoCartesianCounits ε e := by
  have := hp.1
  let O : B → Prop := fun _ => True
  let St : ((ihom (nerve (Stage O W))).obj X).Subcomplex :=
    stageSections p G Set.univ Set.univ
  have hA := quasicategory_fullSections p
    (nerveMap (Stage.bottom O W ⋙ Stage.proj O W ⋙ G)) Set.univ
  have hB := quasicategory_fullSections p (nerveMap G) Set.univ
  have : Quasicategory (St : SSet.{u}) := quasicategory_fullSections p _ _
  obtain ⟨j, r, T, hjι, hrρ, hr, hT₀, hT₁, hTj, hrT, hT⟩ := exists_wideStageReflection W p G
  let ρ : (St : SSet.{u}) ⟶ (widePartSections W p G : SSet.{u}) :=
    restrictBottom p G Set.univ Set.univ
  have time_one : ∀ b : Stage O W, ¬ Stage.IsBottom O W b → b.time = 1 := fun b hb => by
    have h : b.time ≠ 0 := hb
    omega
  have key : ∀ a', ∃ m, ρ.app (op ⦋0⦌) m = a' ∧ IsInitialOver ρ m ∧
      ∀ b, ¬ Stage.IsBottom O W b → NerveCone.IsColimitOver p
        (nerveMap (KanExtension.cone (Stage.IsBottom O W) (ComposableArrows.mk₀ b)) ≫
          (homVertexEquiv _ X).symm m.1) := by
    refine exists_leftKanExtension_restrictBottom (fun s hs _ b hb => ?_)
      fun _ _ _ _ => trivial
    let K := KanExtension.Below (Stage.IsBottom O W) b
    let ht := isTerminalWidePoint hε (time_one b hb)
    let D₀ : nerve K ⟶ X := nerveMap (CostructuredArrow.proj _ b) ≫ s
    let w : nerve (Join K (Fin 1)) ⟶ nerve D :=
      nerveMap (KanExtension.cone (Stage.IsBottom O W) (ComposableArrows.mk₀ b)) ≫
        nerveMap (Stage.proj O W ⋙ G)
    have hD : D₀ ≫ p = nerveMap (Join.inclLeft K (Fin 1)) ≫ w := by
      rw [Category.assoc, hs]
      rfl
    let t : K := CostructuredArrow.mk (S := Stage.bottom O W) (Y := widePoint W (R b.obj))
      ⟨ε b.obj, time_one b hb ▸ Fin.zero_le _,
        fun h => absurd (time_one b hb ▸ h) (by decide)⟩
    obtain ⟨x, hx₁, hx, hco⟩ := hp.2 (D₀.app (op ⦋0⦌) (nerveEquiv.symm t))
      (w.app _ (nerve.edgeMk (Join.edge t (0 : Fin 1))).edge) (by
        rw [← δ_naturality_apply, (nerve.edgeMk (Join.edge t (0 : Fin 1))).src_eq]
        exact congrArg (fun φ : nerve K ⟶ nerve D => φ.app (op ⦋0⦌) (nerveEquiv.symm t)) hD.symm)
    obtain ⟨F, hF₁, hF₂, hF₃, -⟩ :=
      NerveCone.exists_isColimitOver_of_isTerminal ht D₀ w hD x hx₁ hx hco
    exact ⟨F, hF₂, hF₃, hF₁⟩
  choose g hg hgi hgc using key
  let m := g a
  have H₀ : ι₀ ≫ T ≫ ρ = ρ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ρ) hT₀).trans (Category.id_comp ρ))
  have H₁ : ι₁ ≫ T ≫ ρ = j ≫ r ≫ ρ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ρ) hT₁).trans (Category.assoc _ _ _))
  have huniv := isUniversalArrow_componentEdge (A := ⟨_, hA⟩) (B := ⟨_, hB⟩) ρ j r T g hg hgi hr
    hT₀ hT₁ hTj hrT H₀ H₁ m fun η hη => by
      have h := (hgi (ρ.app _ m)).isInvertibleEdge (hgi a) η
        ((Edge.InvStruct.invStructId (ρ.app _ m)).ofEq hη.symm)
      exact (SSet.isInvertibleEdge_iff_isIso_homMk _).1
        ((isInvertibleEdge_iff_edge _).1 (((isInvertibleEdge_iff_edge η).2 h).map j))
  let d := j.app _ m
  let e₀ := componentEdge (T ≫ ρ) H₀ H₁ m
  have hd₁ := congrArg (fun φ : _ ⟶ (widePartSections W p G : SSet.{u}) => φ.app (op ⦋0⦌) d) hrρ
  let e : Edge a ((restrictWide W p G).app _ d) := e₀.ofEq (hg a) hd₁
  have hue : ∀ (F : (baseSections p G : SSet.{u}) ⟶ (widePartSections W p G : SSet.{u})),
      r ≫ ρ = F → ∀ e' : Edge a (F.app _ d), e'.edge = e₀.edge → IsUniversalArrow F e' :=
    fun F hF e' he' => by
      subst hF
      exact huniv.of_endpoints_eq (hg a) rfl e' he'
  refine ⟨d, e, hue _ hrρ e (edge_ofEq e₀ (hg a) hd₁), fun b => ?_⟩
  let x₀ : Stage O W := ⟨R b, 0, fun _ => trivial⟩
  let t := (homVertexEquiv (nerve (Stage O W)) X).symm m.1
  let f₀ : x₀ ⟶ (Stage.top O W).obj (R b) := (Stage.toTop O W).app x₀
  let f₁ : (Stage.top O W).obj (R b) ⟶ (Stage.top O W).obj b := (Stage.top O W).map (ε b)
  have hval : ∀ {Y Z : SSet.{u}} (f : (St : SSet.{u}) ⟶ Y) (g : Y ⟶ Z)
      (k : (St : SSet.{u}) ⟶ Z), f ≫ g = k → g.app (op ⦋0⦌) (f.app _ m) = k.app _ m :=
    fun f g k h => by rw [← h, NatTrans.comp_app_apply]
  have hd : d.1 =
      ((MonoidalClosed.pre (nerveMap (Stage.top O W))).app X).app (op ⦋0⦌) m.1 :=
    (hval _ _ _ hjι).trans (NatTrans.comp_app_apply _ _ _ _)
  have htop : (homVertexEquiv (nerve B) X).symm d.1 = nerveMap (Stage.top O W) ≫ t := by
    rw [hd]
    exact homVertexEquiv_symm_pre_app (nerveMap (Stage.top O W)) m.1
  have hbot : ρ ≫ wideValue (R b) = St.ι ≫ evalVertex X (nerveEquiv.symm x₀) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (restrict_ι _ _ _)).trans
      ((Category.assoc _ _ _).trans (congrArg (St.ι ≫ ·) ((pre_evalVertex _ _).trans
        (congrArg (evalVertex X) (ComposableArrows.ext₀ rfl))))))
  refine ⟨t.app (op ⦋2⦌) (ComposableArrows.mk₂ f₀ f₁), ?_, ?_, ?_⟩
  · refine (δ_naturality_apply t 2 _).symm.trans
      ((congrArg (t.app (op ⦋1⦌)) (nerve.δ₂_mk₂_eq f₀ f₁)).trans ?_)
    have hp₁ : (T ≫ ρ) ≫ wideValue (R b) = T ≫ St.ι ≫ evalVertex X (nerveEquiv.symm x₀) :=
      (Category.assoc _ _ _).trans (congrArg (T ≫ ·) hbot)
    refine ((evalVertex_stageReflection T hT m x₀).symm.trans ?_)
    rw [← hp₁, NatTrans.comp_app_apply]
    rfl
  · refine (δ_naturality_apply t 0 _).symm.trans
      ((congrArg (t.app (op ⦋1⦌)) (nerve.δ₀_mk₂_eq f₀ f₁)).trans ?_)
    rw [htop]
    exact congrArg (t.app (op ⦋1⦌)) (nerveMap_app_mk₁ _ _).symm
  · refine (congrArg (IsCoCartesianEdge p) (Eq.trans (congrArg (t.app (op ⦋1⦌)) ?_)
      (δ_naturality_apply t 1 _))).mp
      (isCoCartesianEdge_counitArrow hε b t (hgc a _ (show (1 : Fin 2) ≠ 0 by decide)))
    refine Eq.trans ?_ (nerve.δ₁_mk₂_eq f₀ f₁).symm
    refine ComposableArrows.ext₁ rfl rfl (Stage.hom_ext ?_)
    change ε b = 𝟙 (R b) ≫ (𝟙 (R b) ≫ ε b) ≫ 𝟙 b
    simp

/-- **A map is universal when its components followed by the counits are coCartesian.** -/
theorem isUniversalArrow_restrictWide (hp : IsCoCartesianFibration p)
    (hε : ∀ {a b : B} (f : a ⟶ b), ∃! g, W g ∧ g ≫ ε b = f)
    {a : (widePartSections W p G : SSet.{u}) _⦋0⦌} {d' : (baseSections p G : SSet.{u}) _⦋0⦌}
    {e' : Edge a ((restrictWide W p G).app _ d')} (he' : HasCoCartesianCounits ε e') :
    IsUniversalArrow (restrictWide W p G) e' := by
  have := hp.1
  have := quasicategory_of_innerFibration p
  have := quasicategory_fullSections p (nerveMap G) Set.univ
  have := quasicategory_fullSections p
    (nerveMap (Stage.bottom _ W ⋙ Stage.proj (fun _ : B => True) W ⋙ G)) Set.univ
  obtain ⟨d, e, hu, he⟩ := exists_isUniversalArrow_restrictWide (G := G) hp hε a
  obtain ⟨χ, hχ⟩ := (hu.exists_compStruct e')
  obtain ⟨s⟩ := hχ
  refine hu.of_isInvertibleEdge χ ?_ s
  let u : nerve B ⟶ nerve D := nerveMap G
  have hdeg : ((ihom (nerve B)).map p).app _ χ.edge.1 =
      ((ihom (nerve B)).obj (nerve D)).σ 0 (homVertexEquiv (nerve B) (nerve D) u) := by
    obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 χ.edge.2.1
    rw [← hf]
    exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => ((ihom (nerve B)).obj (nerve D)).map r.op _)
      (Subsingleton.elim _ _)
  refine isInvertibleEdge_sections (p := p) (u := u) _ χ hdeg (fun x hx _ =>
    ⟨(Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨_, hx.symm⟩, fun _ => trivial⟩) fun v => ?_
  obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective v
  obtain ⟨σ, hσ₂, hσ₀, hσ₁⟩ := he b
  obtain ⟨σ', hσ'₂, hσ'₀, hσ'₁⟩ := he' b
  have hres : ∀ z, (wideValue (R b)).app _ ((restrictWide W p G).app _ z) =
      (baseValue (R b)).app (op ⦋0⦌) z :=
    fun z => congrArg (fun φ => φ.app (op ⦋0⦌) z) (restrictWide_wideValue (R b))
  let η := nerve.edgeMk (ε b)
  let H : (baseSections p G : SSet.{u}) ⊗ Δ[1] ⟶ X := (baseSections p G).ι ▷ _ ≫ evalAtEdge X η
  have h₀ : ι₀ ≫ H = baseValue (R b) := by
    rw [ι₀_comp_assoc]
    exact congrArg ((baseSections p G).ι ≫ ·) (ι₀_evalAtEdge X η)
  have h₁ : ι₁ ≫ H = baseValue b := by
    rw [ι₁_comp_assoc]
    exact congrArg ((baseSections p G).ι ≫ ·) (ι₁_evalAtEdge X η)
  let ν := fun z => componentEdge H h₀ h₁ z
  have hν : ∀ z, (ν z).edge =
      ((homVertexEquiv (nerve B) X).symm z.1).app (op ⦋1⦌) (ComposableArrows.mk₁ (ε b)) := fun z => by
    refine (component_eq_app_σ H z).symm.trans ?_
    rw [lift_whiskerRight_assoc, const_comp]
    exact component_evalAtEdge X η z.1
  let eR := (e.map (wideValue (R b))).ofEq rfl (hres d)
  let eR' := (e'.map (wideValue (R b))).ofEq rfl (hres d')
  let c : Edge ((wideValue (R b)).app _ a) ((baseValue b).app _ d) := Edge.mk (X.δ 1 σ)
    ((δ_comp_δ_self_apply (i := 1) σ).trans ((congrArg (X.δ 1) hσ₂).trans eR.src_eq))
    ((δ_comp_δ_self_apply (i := 0) σ).symm.trans ((congrArg (X.δ 0) (hσ₀.trans (hν d).symm)).trans
      (ν d).tgt_eq))
  let c' : Edge ((wideValue (R b)).app _ a) ((baseValue b).app _ d') := Edge.mk (X.δ 1 σ')
    ((δ_comp_δ_self_apply (i := 1) σ').trans ((congrArg (X.δ 1) hσ'₂).trans eR'.src_eq))
    ((δ_comp_δ_self_apply (i := 0) σ').symm.trans ((congrArg (X.δ 0) (hσ'₀.trans (hν d').symm)).trans
      (ν d').tgt_eq))
  have k₁ : Edge.CompStruct eR (ν d) c := Edge.CompStruct.mk σ hσ₂ (hσ₀.trans (hν d).symm) rfl
  have k₂ : Edge.CompStruct eR' (ν d') c' :=
    Edge.CompStruct.mk σ' hσ'₂ (hσ'₀.trans (hν d').symm) rfl
  have k₃ : Edge.CompStruct eR (χ.map (baseValue (R b))) eR' :=
    Edge.CompStruct.mk ((wideValue (R b)).app _ s.simplex)
      (by rw [← δ_naturality_apply, s.d₂]; rfl)
      (by
        rw [← δ_naturality_apply, s.d₀]
        exact congrArg (fun φ : (baseSections p G : SSet.{u}) ⟶ X => φ.app (op ⦋1⦌) χ.edge)
          (restrictWide_wideValue (W := W) (R b)))
      (by rw [← δ_naturality_apply, s.d₁]; rfl)
  obtain ⟨τ⟩ := (TwoCells.nonempty_compStruct_iff c (χ.map (baseValue b)) c').2 (by
    rw [← HomotopyCategory.homMk_comp_homMk k₁.toTruncated,
      ← HomotopyCategory.homMk_comp_homMk k₂.toTruncated,
      ← HomotopyCategory.homMk_comp_homMk k₃.toTruncated, Category.assoc, Category.assoc,
      homMk_componentEdge_comp H h₀ h₁ χ])
  have hcart : IsCoCartesianEdge p ((baseValue b).app _ χ.edge) := by
    have h := IsCoCartesianEdge.second_of_triangle (p := p) inferInstance τ.simplex
      (τ.d₂.symm ▸ hσ₁) (τ.d₁.symm ▸ hσ'₁)
    exact (congrArg (IsCoCartesianEdge p) τ.d₀).mp h
  obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1
    (evalAt_mem_fibre (p := p) hdeg (nerveEquiv.symm b))
  obtain ⟨I⟩ := hcart.invStruct_of_degenerate (hf.symm.trans
    (congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => (nerve D).map r.op _) (Subsingleton.elim f (SimplexCategory.σ 0))))
  exact ⟨I⟩

end FieldTheoryResults.DefectTriple

end
