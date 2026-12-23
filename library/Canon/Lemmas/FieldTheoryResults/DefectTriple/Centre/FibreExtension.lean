/-
Families of inert-preserving maps on a fibre from the small families.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.FibreStageCones

/-!
# Extension from the small families of a fibre

Over a symmetric monoidal infinity-category a map on a fibre of the lettered families that keeps
the inert morphisms is right Kan extended from the small families, stage by stage, and every map
there that keeps inert morphisms to single points extends to one; this holds in families, with
prescribed values on part of the parameters (Lurie, *Higher algebra*, Lemma 3.1.3.4; *Higher
topos theory*, Proposition 4.3.2.15).

## Main definitions and results

* `FieldTheoryResults.DefectTriple.LetterFibre.stageInclusion`.
* `LetterFibre.exists_stage_extension`, `LetterFibre.exists_fibre_extension`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory InfinityCat
open InfinityCat.KanExtension InfinityCat.SectionKan

noncomputable section

namespace FieldTheoryResults.DefectTriple.LetterFibre

variable {S : Letters.{u}} {p : ℕ}

/-- A family of a stage is in each later one. -/
theorem inStage_mono {l : ℕ} (h : p ≤ l) {x : LetterFibre S} (hx : InStage S p x) :
    InStage S l x :=
  hx.imp_right fun h' => h'.trans h

/-- The inclusion of a stage in a later one. -/
def stageInclusion (S : Letters.{u}) {p l : ℕ} (h : p ≤ l) : Stage S p ⥤ Stage S l where
  obj x := ⟨x.obj, inStage_mono h x.property⟩
  map f := ObjectProperty.homMk f.hom

/-- An object of the previous stage is in it. -/
theorem inStage_of_isLower {x : Stage S (p + 1)} (h : IsLower (p + 1) (op x)) :
    InStage S p x.obj :=
  h.imp_right Nat.le_of_lt_succ

/-- The chains in the previous stage, as chains of that stage. -/
def toPreviousStage : (KanExtension.chainsIn (IsLower (S := S) (p + 1)) : SSet.{u}) ⟶
    nerve (Stage S p) where
  app d := ↾fun x => ObjectProperty.lift (InStage S p)
    ((x.1 : ComposableArrows (Stage S (p + 1)) d.unop.len) ⋙ ObjectProperty.ι _)
    fun i => inStage_of_isLower (x.2 i)
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}}

/-- A stage map with coCartesian legs, restricted to the previous stage. -/
theorem hasLowerLegs_of_hasInertLegs {G : nerve (Stage S p) ⟶ V}
    (hG : HasInertLegs q (ObjectProperty.ι _) G) :
    HasLowerLegs q ((KanExtension.chainsIn (IsLower (S := S) p)).ι ≫ G) :=
  fun _ _ f _ hf h1 => hG f hf h1

/-- A leg of a cone read off from a map on the stage. -/
theorem outsideCone_point (G : nerve (Stage S p) ⟶ V) {b : Stage S p}
    (e : StageBelow b) :
    opObjEquiv ((nerveMap (outsideCone (IsLower p) (op b)) ≫ dual (𝟭 _) G).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (Join.edge e (0 : Fin 1)))) =
      G.app (op ⦋1⦌) (ComposableArrows.mk₁ e.hom.unop) :=
  (LabelledSemiInert.dual_edge_comp _ _ e).trans (congrArg (G.app (op ⦋1⦌))
    (ComposableArrows.ext₁ rfl rfl ((congrArg Quiver.Hom.unop (Category.comp_id e.hom)).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm)))

/-- A family outside the previous stage has two points or more. -/
theorem two_le_of_not_isLower {b : Stage S p} (hb : ¬ IsLower p (op b)) :
    2 ≤ memberCount b.obj := by
  by_contra h
  exact hb (Or.inl (isSmallFibre_of_le_one (Nat.le_of_lt_succ (not_le.1 h))))

variable [IsSymmetricMonoidal q]

/-- A map on a stage extended by cones with coCartesian legs at the points keeps the legs. -/
theorem hasInertLegs_of_cones (G : nerve (Stage S p) ⟶ V)
    (hl : HasLowerLegs q ((KanExtension.chainsIn (IsLower (S := S) p)).ι ≫ G))
    (hF : ∀ b (hb : ¬ IsLower p (op b)), HasStageLegs q (two_le_of_not_isLower hb)
      (nerveMap (outsideCone (IsLower p) (op b)) ≫ dual (𝟭 _) G)) :
    HasInertLegs q (ObjectProperty.ι _) G := by
  intro a c f hf h1
  have hq := (IsSymmetricMonoidal.isCoCartesianFibration (p := q))
  have hc : IsLower p (op c) := Or.inl (isSmallFibre_of_le_one h1.le)
  have hlow : ∀ {a c : Stage S p} (f : a ⟶ c), IsLower p (op a) → IsLower p (op c) →
      IsInertHom f.hom → memberCount c.obj = 1 →
      IsCoCartesianEdge q (sectionEdge G f).edge := fun {a c} f ha hc hf h1 => hl f (fun i => by
    fin_cases i
    exacts [ha, hc]) hf h1
  by_cases ha : IsLower p (op a)
  · exact hlow f ha hc hf h1
  have h2 := two_le_of_not_isLower ha
  -- through the projection to the point it uses
  obtain ⟨t⟩ : Nonempty (Pts c.obj) :=
    Fintype.card_pos_iff.1 (by rw [card_pts]; exact Nat.lt_of_lt_of_le Nat.zero_lt_one h1.ge)
  have : Subsingleton (Pts c.obj) :=
    Fintype.card_le_one_iff_subsingleton.1 ((card_pts c.obj).trans h1).le
  obtain ⟨i, hi⟩ := hf t
  obtain ⟨k, hk, -⟩ := existsUnique_fac_toPart (p := (· = i)) f.hom fun t' j hj => by
    rw [Subsingleton.elim t' t] at hj
    exact List.mem_singleton.1 ((hi : fibreList f.hom t = [i]) ▸ hj)
  let s : Stage S p := ⟨single a.obj i, Or.inl (isSmallFibre_of_le_one (memberCount_single _ i).le)⟩
  have hs : IsLower p (op s) := Or.inl (isSmallFibre_of_le_one (memberCount_single _ i).le)
  let π : a ⟶ s := ObjectProperty.homMk (toPart a.obj (· = i))
  let k' : s ⟶ c := ObjectProperty.homMk k
  obtain rfl : π ≫ k' = f := ObjectProperty.hom_ext _ hk
  have h₁ : IsCoCartesianEdge q (sectionEdge G π).edge := by
    have h := hF a ha i
    rw [outsideCone_point] at h
    exact h
  have h₂ := hlow k' hs hc (isInertHom_of_comp (isInertHom_toPart a.obj (· = i)) hf) h1
  obtain ⟨σ⟩ := nonempty_compStruct_sectionEdge G π k'
  have h₃ := IsCoCartesianEdge.long_of_triangle hq.1 σ.simplex (σ.d₂.symm ▸ h₁) (σ.d₀.symm ▸ h₂)
  exact (congrArg (IsCoCartesianEdge q) σ.d₁).mp h₃

/-- **One stage.**  Families on a stage extend to the next, with given values on part of the
parameters. -/
theorem exists_stage_extension {K : SSet.{u}} (K₀ : K.Subcomplex)
    (g : nerve (Stage S p) ⊗ K ⟶ V) (hg : g ≫ q = fst _ _ ≫ stageBase S p)
    (hgl : ∀ t : K _⦋0⦌,
      HasInertLegs q (ObjectProperty.ι _) (lift (𝟙 _) (SSet.const t) ≫ g))
    (G₀ : nerve (Stage S (p + 1)) ⊗ (K₀ : SSet.{u}) ⟶ V)
    (hG₀q : G₀ ≫ q = fst _ _ ≫ stageBase S (p + 1))
    (hG₀l : ∀ t : (K₀ : SSet.{u}) _⦋0⦌,
      HasInertLegs q (ObjectProperty.ι _) (lift (𝟙 _) (SSet.const t) ≫ G₀))
    (hagree : nerveMap (stageInclusion S (Nat.le_add_right p 1)) ▷ (K₀ : SSet.{u}) ≫ G₀ =
      nerve (Stage S p) ◁ K₀.ι ≫ g) :
    ∃ G : nerve (Stage S (p + 1)) ⊗ K ⟶ V,
      nerveMap (stageInclusion S (Nat.le_add_right p 1)) ▷ K ≫ G = g ∧
      nerve (Stage S (p + 1)) ◁ K₀.ι ≫ G = G₀ ∧
      G ≫ q = fst _ _ ≫ stageBase S (p + 1) ∧
      ∀ t : K _⦋0⦌, HasInertLegs q (ObjectProperty.ι _) (lift (𝟙 _) (SSet.const t) ≫ G) := by
  have hq := (IsSymmetricMonoidal.isCoCartesianFibration (p := q))
  have := hq.1
  have hlim : ∀ G, HasInertLegs q (ObjectProperty.ι _) G → G ≫ q = stageBase S (p + 1) →
      ∀ b, ¬ IsLower (p + 1) b → NerveCone.IsColimitOver (opFunctor.map q)
        (nerveMap (outsideCone (IsLower (p + 1)) b) ≫ dual (𝟭 _) G) := fun G hG hGq b hb => by
    obtain ⟨X, rfl⟩ : ∃ X, op X = b := ⟨b.unop, rfl⟩
    refine isColimitOver_stageCone ((KanExtension.chainsIn (IsLower (p + 1))).ι ≫ G)
      (by rw [Category.assoc, hGq]) (hasLowerLegs_of_hasInertLegs hG) (two_le_of_not_isLower hb) _
      ?_ rfl fun i => ?_
    · rw [Category.assoc, dual_comp_opFunctor_map, hGq]
    · rw [outsideCone_point]
      exact hG _ (isInertHom_toPart X.obj (· = i)) (memberCount_single X.obj i)
  have hex : ∀ g : (KanExtension.chainsIn (IsLower (S := S) (p + 1)) : SSet.{u}) ⟶ V,
      g ≫ q = (KanExtension.chainsIn (IsLower (S := S) (p + 1))).ι ≫ stageBase S (p + 1) →
      HasLowerLegs q g → ∃ G, (KanExtension.chainsIn (IsLower (p + 1))).ι ≫ G = g ∧
        G ≫ q = stageBase S (p + 1) ∧ HasInertLegs q (ObjectProperty.ι _) G := fun g hg hgl => by
    have hcone : ∀ b (hb : ¬ IsLower (p + 1) b),
        ∃ F : nerve (Join (Below (IsLower (S := S) (p + 1)) b) (Fin 1)) ⟶ V.op,
          nerveMap (Join.inclLeft (Below (IsLower (S := S) (p + 1)) b) (Fin 1)) ≫ F =
            belowGiven b g ∧
          F ≫ opFunctor.map q = belowBase b.unop ∧
          NerveCone.IsColimitOver (opFunctor.map q) F ∧
          HasStageLegs (b := b.unop) q (two_le_of_not_isLower hb) F :=
      fun b hb => exists_stageCone g hg hgl (two_le_of_not_isLower hb)
    choose F hFD hFp hF hleg using hcone
    obtain ⟨G, hGg, hGq, hGF⟩ := exists_chainsIn_extension (q := q) (S := NFin.{u}) g
      (stageBase S (p + 1)) hg F hFp hF hFD
    refine ⟨G, hGg, hGq, hasInertLegs_of_cones G (hGg.symm ▸ hgl) fun b hb => ?_⟩
    exact (hGF (op b) hb).symm ▸ hleg (op b) hb
  have hgiven : ∀ t : K _⦋0⦌, HasLowerLegs q (lift (𝟙 _) (SSet.const t) ≫
      (toPreviousStage (S := S) (p := p) ▷ K ≫ g)) := fun t a c f h hf h1 => by
    let f' : (⟨a.obj, inStage_of_isLower (h 0)⟩ : Stage S p) ⟶
        ⟨c.obj, inStage_of_isLower (h 1)⟩ := ObjectProperty.homMk f.hom
    have e : toPreviousStage.app (op ⦋1⦌) ⟨ComposableArrows.mk₁ f, h⟩ =
        ComposableArrows.mk₁ f' :=
      ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact (congrArg (fun x => IsCoCartesianEdge q (g.app (op ⦋1⦌)
      (x, K.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op t))) e).mpr (hgl t f' hf h1)
  have hG₀ : (KanExtension.chainsIn (IsLower (S := S) (p + 1))).ι ▷ (K₀ : SSet.{u}) ≫ G₀ =
      _ ◁ K₀.ι ≫ toPreviousStage (S := S) (p := p) ▷ K ≫ g := by
    ext d ⟨⟨x, hx⟩, t⟩
    exact congrArg (fun φ => φ.app d (toPreviousStage.app d ⟨x, hx⟩, t)) hagree
  obtain ⟨G, hG, hGq, hGl, hG₀'⟩ := exists_family_extension_of_mono
    (Y := IsLower (S := S) (p + 1)) (q := q) (v := stageBase S (p + 1))
    (Good := {G | HasInertLegs q (ObjectProperty.ι _) G}) {g | HasLowerLegs q g}
    hlim hex K₀.ι (toPreviousStage ▷ K ≫ g) (by rw [Category.assoc, hg]; rfl) hgiven G₀ hG₀
    hG₀q hG₀l
  refine ⟨G, ?_, hG₀', hGq, hGl⟩
  ext d ⟨x, t⟩
  have hx : (nerveMap (stageInclusion S (Nat.le_add_right p 1))).app d x ∈
      (KanExtension.chainsIn (IsLower (S := S) (p + 1))).obj d := fun i =>
    ((x : ComposableArrows _ d.unop.len).obj i).property.imp_right Nat.lt_succ_of_le
  exact congrArg (fun φ => φ.app d (⟨_, hx⟩, t)) hG

/-- A chain lies in the stage of the sum of its sizes. -/
theorem inStage_sum {d : ℕ} (x : ComposableArrows (LetterFibre S) d) (i : Fin (d + 1)) :
    InStage S (∑ j, memberCount (x.obj j)) (x.obj i) :=
  Or.inr (Finset.single_le_sum (f := fun j => memberCount (x.obj j)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i))

/-- **The extension.**  Families on the small families that keep inert morphisms to points extend
to families of maps on the fibre that keep inert morphisms, with given values on part of the
parameters. -/
theorem exists_fibre_extension {K : SSet.{u}} (K₀ : K.Subcomplex)
    (g : nerve (Stage S 0) ⊗ K ⟶ V) (hg : g ≫ q = fst _ _ ≫ stageBase S 0)
    (hgl : ∀ t : K _⦋0⦌,
      HasInertLegs q (ObjectProperty.ι _) (lift (𝟙 _) (SSet.const t) ≫ g))
    (G₀ : nerve (LetterFibre S) ⊗ (K₀ : SSet.{u}) ⟶ V)
    (hG₀q : G₀ ≫ q = fst _ _ ≫ nerveMap (fibreIndex S))
    (hG₀l : ∀ t : (K₀ : SSet.{u}) _⦋0⦌, KeepsInert q (lift (𝟙 _) (SSet.const t) ≫ G₀))
    (hagree : nerveMap (ObjectProperty.ι (InStage S 0)) ▷ (K₀ : SSet.{u}) ≫ G₀ =
      nerve (Stage S 0) ◁ K₀.ι ≫ g) :
    ∃ G : nerve (LetterFibre S) ⊗ K ⟶ V,
      nerveMap (ObjectProperty.ι (InStage S 0)) ▷ K ≫ G = g ∧
      nerve (LetterFibre S) ◁ K₀.ι ≫ G = G₀ ∧
      G ≫ q = fst _ _ ≫ nerveMap (fibreIndex S) ∧
      ∀ t : K _⦋0⦌, KeepsInert q (lift (𝟙 _) (SSet.const t) ≫ G) := by
  let At (n : ℕ) := {G : nerve (Stage S n) ⊗ K ⟶ V //
    G ≫ q = fst _ _ ≫ stageBase S n ∧
    (∀ t : K _⦋0⦌, HasInertLegs q (ObjectProperty.ι _) (lift (𝟙 _) (SSet.const t) ≫ G)) ∧
    nerveMap (ObjectProperty.ι (InStage S n)) ▷ (K₀ : SSet.{u}) ≫ G₀ =
      nerve (Stage S n) ◁ K₀.ι ≫ G}
  have next : ∀ n (G : At n), ∃ G' : At (n + 1),
      nerveMap (stageInclusion S (Nat.le_add_right n 1)) ▷ K ≫ G'.1 = G.1 := by
    rintro n ⟨G, hGq, hGl, hG₀⟩
    obtain ⟨G', h₁, h₂, h₃, h₄⟩ := exists_stage_extension K₀ G hGq hGl
      (nerveMap (ObjectProperty.ι (InStage S (n + 1))) ▷ (K₀ : SSet.{u}) ≫ G₀)
      (by rw [Category.assoc, hG₀q]; rfl)
      (fun t a c f hf _ => (congrArg (fun x => IsCoCartesianEdge q (G₀.app (op ⦋1⦌)
        (x, (K₀ : SSet.{u}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op t)))
        (nerveMap_app_mk₁ (ObjectProperty.ι (InStage S (n + 1))) f)).mpr (hG₀l t f.hom hf))
      (by
        ext d ⟨x, t⟩
        exact congrArg (fun φ => φ.app d (x, t)) hG₀)
    exact ⟨⟨G', h₃, h₄, h₂.symm⟩, h₁⟩
  choose next hnext using next
  let seq : ∀ n, At n := fun n => n.rec ⟨g, hg, hgl, hagree⟩ next
  have compat : ∀ {k l : ℕ} (h : k ≤ l) d (x : (nerve (Stage S k)).obj d) (t : K.obj d),
      (seq l).1.app d ((nerveMap (stageInclusion S h)).app d x, t) = (seq k).1.app d (x, t) := by
    intro k l h
    induction h with
    | refl => intro d x t; rfl
    | @step l h ih =>
      intro d x t
      refine Eq.trans ?_ (ih d x t)
      exact congrArg (fun φ => φ.app d ((nerveMap (stageInclusion S h)).app d x, t))
        (hnext l (seq l))
  let lvl : ∀ d, (nerve (LetterFibre S)).obj d → ℕ := fun d x =>
    ∑ j, memberCount ((x : ComposableArrows (LetterFibre S) d.unop.len).obj j)
  let up : ∀ d (x : (nerve (LetterFibre S)).obj d), (nerve (Stage S (lvl d x))).obj d := fun d x =>
    ObjectProperty.lift _ (x : ComposableArrows (LetterFibre S) d.unop.len) (inStage_sum _)
  let G : nerve (LetterFibre S) ⊗ K ⟶ V :=
    { app := fun d => ↾fun z => (seq (lvl d z.1)).1.app d (up d z.1, z.2)
      naturality := fun d d' φ => ConcreteCategory.hom_ext _ _ fun z => by
        have h₁ := compat (le_max_left (lvl d' ((nerve (LetterFibre S)).map φ z.1)) (lvl d z.1)) d'
          (up d' ((nerve (LetterFibre S)).map φ z.1)) (K.map φ z.2)
        have h₂ := compat (le_max_right (lvl d' ((nerve (LetterFibre S)).map φ z.1)) (lvl d z.1)) d
          (up d z.1) z.2
        refine h₁.symm.trans (Eq.trans ?_ (congrArg (V.map φ) h₂))
        exact NatTrans.naturality_apply (seq _).1 φ
          (((nerveMap (stageInclusion S (le_max_right
            (lvl d' ((nerve (LetterFibre S)).map φ z.1)) (lvl d z.1)))).app d (up d z.1), z.2) :
            (nerve (Stage S _) ⊗ K : SSet.{u}).obj d) }
  have hGq : G ≫ q = fst _ _ ≫ nerveMap (fibreIndex S) := by
    ext d ⟨x, t⟩
    exact congrArg (fun φ => φ.app d (up d x, t)) (seq (lvl d x)).2.1
  refine ⟨G, ?_, ?_, hGq, fun t => ?_⟩
  · ext d ⟨x, t⟩
    exact compat (Nat.zero_le _) d x t
  · ext d ⟨x, t⟩
    exact (congrArg (fun φ => φ.app d (up d x, t)) (seq (lvl d x)).2.2.2).symm
  · refine keepsInert_of_hasInertLegs _ ?_ fun a c f hf h1 => ?_
    · rw [Category.assoc, hGq]
      exact (lift_fst_assoc _ _ _).trans (Category.id_comp _)
    let n := lvl (op ⦋1⦌) (ComposableArrows.mk₁ f)
    let f' : (⟨a, inStage_sum (ComposableArrows.mk₁ f) 0⟩ : Stage S n) ⟶
        ⟨c, inStage_sum (ComposableArrows.mk₁ f) 1⟩ := ObjectProperty.homMk f
    have e : up (op ⦋1⦌) (ComposableArrows.mk₁ f) = ComposableArrows.mk₁ f' :=
      ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact (congrArg (fun x => IsCoCartesianEdge q ((seq n).1.app (op ⦋1⦌)
      (x, K.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op t))) e).mpr ((seq n).2.2.1 t f' hf h1)

end FieldTheoryResults.DefectTriple.LetterFibre

end
