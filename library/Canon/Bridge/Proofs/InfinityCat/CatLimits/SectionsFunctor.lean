import Canon.Bridge.Proofs.InfinityCat.CatLimits.ConeMappingFunctor
import Canon.Lemmas.InfinityCat.AugmentedSections
import Canon.Lemmas.InfinityCat.CoCartesianSectionsRestriction
import Canon.Lemmas.InfinityCat.CoCartesianSectionsTransport
import Canon.Lemmas.InfinityCat.Straightening.MappingSpace
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence

/-!
# CoCartesian sections as a functor of the shape

For a coCartesian fibration `q : X ⟶ K` the coCartesian sections over the simplicial sets over `K`
depend contravariantly on them.  They are glued from their values on simplices, restriction along
a monomorphism is an isofibration, and over a simplex the evaluation at the first vertex is an
equivalence with the fibre.  These are the hypotheses of the induction on cells.

## Main definitions and results

* `InfinityCat.CatLimits.sectionsFunctor`: the functor.
* `InfinityCat.CatLimits.isGluedOnSimplices_sectionsFunctor`.
* `InfinityCat.CatLimits.isIsofibration_sectionsFunctor_map`.
* `InfinityCat.CatLimits.isEquivalence_sectionsEvalStart`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet Limits

namespace InfinityCat.CatLimits

variable {X K : SSet.{u}}

/-- The map over which the sections over a simplicial set over `K` are taken. -/
noncomputable abbrev sectionsBase (L : Over K) : L.left ⊗ (Δ[0] : SSet.{u}) ⟶ K :=
  fst _ _ ≫ L.hom

/-- Restriction along a map over `K` carries sections to sections. -/
theorem range_sectionsFunctorMap_le (q : X ⟶ K) {A B : Over K} (g : A ⟶ B) :
    Subcomplex.range ((coCartesianSections q (sectionsBase B)).ι ≫
      (MonoidalClosed.pre g.left).app X ▷ (Δ[0] : SSet.{u})) ≤
        coCartesianSections q (sectionsBase A) :=
  (coCartesianSections_range_restrict_le q _ g.left).trans
    (le_of_eq (by rw [sectionsBase, whiskerRight_fst_assoc, Over.w]))

/-- The coCartesian sections of `q` over the simplicial sets over its base, as a functor. -/
noncomputable def sectionsFunctor (q : X ⟶ K) : (Over K)ᵒᵖ ⥤ SSet.{u} where
  obj L := coCartesianSections q (sectionsBase L.unop)
  map g := Subcomplex.lift _ (range_sectionsFunctorMap_le q g.unop)
  map_id L := by
    rw [← cancel_mono (coCartesianSections q (sectionsBase L.unop)).ι, Subcomplex.lift_ι]
    simp
  map_comp {A B C} g g' := by
    rw [← cancel_mono (coCartesianSections q (sectionsBase C.unop)).ι, Category.assoc,
      Subcomplex.lift_ι, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc]
    simp

variable {q : X ⟶ K}

/-- A simplex of sections over the point is determined by its map. -/
theorem sections_ext {L : Over K} {d : SimplexCategoryᵒᵖ}
    {y y' : ((sectionsFunctor q).obj (op L)).obj d} (h : y.1.1 = y'.1.1) : y = y' :=
  Subtype.ext (Prod.ext h (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _))

/-! ### Gluing -/

/-- The simplices of the maps out of `L` are the maps out of `L` into the maps out of a
simplex. -/
noncomputable def homSimplexEquiv (X L : SSet.{u}) (m : ℕ) :
    ((ihom L).obj X) _⦋m⦌ ≃ (L ⟶ (ihom (Δ[m] : SSet.{u})).obj X) where
  toFun a := MonoidalClosed.curry
    ((β_ (Δ[m] : SSet.{u}) L).hom ≫ MonoidalClosed.uncurry (SSet.yonedaEquiv.symm a))
  invFun φ := SSet.yonedaEquiv (MonoidalClosed.curry
    ((β_ L (Δ[m] : SSet.{u})).hom ≫ MonoidalClosed.uncurry φ))
  left_inv a := by simp [SymmetricCategory.symmetry_assoc]
  right_inv φ := by simp [SymmetricCategory.symmetry_assoc]

/-- The two forms of a simplex of maps commute with restriction. -/
theorem homSimplexEquiv_pre {L L' : SSet.{u}} (f : L' ⟶ L) {m : ℕ}
    (a : ((ihom L).obj X) _⦋m⦌) :
    homSimplexEquiv X L' m (((MonoidalClosed.pre f).app X).app _ a) =
      f ≫ homSimplexEquiv X L m a := by
  dsimp [homSimplexEquiv]
  rw [← MonoidalClosed.curry_natural_left, ← SSet.yonedaEquiv_symm_comp,
    MonoidalClosed.uncurry_pre_app, ← Category.assoc, ← Category.assoc,
    ← BraidedCategory.braiding_naturality_right]

/-- Simplices of maps are glued from their restrictions to simplices. -/
theorem existsUnique_homSimplex (X L : SSet.{u}) (m : ℕ)
    (a : ∀ (n : ℕ), ((Δ[n] : SSet.{u}) ⟶ L) → ((ihom (Δ[n] : SSet.{u})).obj X) _⦋m⦌)
    (ha : ∀ (k n : ℕ) (θ : (Δ[k] : SSet.{u}) ⟶ Δ[n]) (t : Δ[n] ⟶ L),
      ((MonoidalClosed.pre θ).app X).app _ (a n t) = a k (θ ≫ t)) :
    ∃! b : ((ihom L).obj X) _⦋m⦌, ∀ (n : ℕ) (t : Δ[n] ⟶ L),
      ((MonoidalClosed.pre t).app X).app _ b = a n t := by
  obtain ⟨φ, hφ, hφ'⟩ := isSheafOnSimplices_yoneda ((ihom (Δ[m] : SSet.{u})).obj X) L
    (fun n t => homSimplexEquiv X _ m (a n t)) fun k n θ t =>
      (homSimplexEquiv_pre θ (a n t)).symm.trans (congrArg _ (ha k n θ t))
  refine ⟨(homSimplexEquiv X L m).symm φ, fun n t => (homSimplexEquiv X _ m).injective ?_,
    fun b hb => (homSimplexEquiv X L m).eq_symm_apply.2 (hφ' _ fun n t => ?_)⟩
  · rw [homSimplexEquiv_pre, Equiv.apply_symm_apply]
    exact hφ n t
  · exact (homSimplexEquiv_pre t b).symm.trans (congrArg _ (hb n t))

/-- **CoCartesian sections are glued from their values on simplices.** -/
theorem isGluedOnSimplices_sectionsFunctor (q : X ⟶ K) :
    IsGluedOnSimplices (sectionsFunctor q) := by
  refine IsGluedOnSimplices.of_levelwise fun m C x hx => ?_
  obtain ⟨b, hb, hb'⟩ := existsUnique_homSimplex X C.left m (fun n t => (x n t).1.1)
    fun k n θ t => congrArg (fun z => z.1.1) (hx k n θ t)
  let pt : (Δ[0] : SSet.{u}) _⦋m⦌ :=
    (Δ[0] : SSet.{u}).map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op (stdSimplex.obj₀Equiv.symm 0)
  have hpt : ∀ w : (Δ[0] : SSet.{u}) _⦋m⦌, w = pt := fun w =>
    SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _
  have hmem : ((b, pt) : ((ihom C.left).obj X ⊗ Δ[0]).obj _) ∈
      (coCartesianSections q (sectionsBase C)).obj (op ⦋m⦌) := by
    refine ⟨?_, fun v e => ?_⟩
    · change ((ihom C.left).map q).app _ b = (MonoidalClosed.curry (sectionsBase C)).app _ pt
      refine (existsUnique_homSimplex K C.left m (fun n t => ((MonoidalClosed.pre t).app K).app _
          (((ihom C.left).map q).app _ b)) fun k n θ t => ?_).unique (fun _ _ => rfl) fun n t => ?_
      · rw [MonoidalClosed.pre_map, NatTrans.comp_app, NatTrans.comp_app_apply]
      · have h₁ := ConcreteCategory.congr_hom
          (NatTrans.congr_app ((MonoidalClosed.pre t).naturality q) (op ⦋m⦌)) b
        rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply] at h₁
        refine Eq.trans ?_ h₁.symm
        rw [hb n t, ← NatTrans.comp_app_apply, MonoidalClosed.curry_pre_app]
        have h₂ : ((ihom (Δ[n] : SSet.{u})).map q).app _ (x n t).1.1 =
            (MonoidalClosed.curry (sectionsBase (Over.mk (t ≫ C.hom)))).app _ (x n t).1.2 :=
          (x n t).2.1
        rw [h₂, hpt (x n t).1.2]
        exact congrArg (fun g : (Δ[n] : SSet.{u}) ⊗ (Δ[0] : SSet.{u}) ⟶ K =>
          (MonoidalClosed.curry g).app _ pt) (whiskerRight_fst_assoc t _ C.hom).symm
    · change IsCoCartesianEdge q (((homVertexEquiv C.left X).symm
        (((ihom C.left).obj X).map v.op b)).app _ e)
      have h : IsCoCartesianEdge q (((homVertexEquiv (Δ[1] : SSet.{u}) X).symm
          (((ihom (Δ[1] : SSet.{u})).obj X).map v.op (x 1 (SSet.yonedaEquiv.symm e)).1.1)).app _
            (SSet.yonedaEquiv (𝟙 _))) :=
        (x 1 (SSet.yonedaEquiv.symm e)).2.2 v _
      rw [← hb 1 (SSet.yonedaEquiv.symm e), ← NatTrans.naturality_apply,
        homVertexEquiv_symm_pre_app, NatTrans.comp_app_apply, ← SSet.yonedaEquiv_comp,
        Category.id_comp, Equiv.apply_symm_apply] at h
      exact h
  refine ⟨⟨(b, pt), hmem⟩, fun n t => sections_ext (hb n t), fun y hy =>
    sections_ext (hb' _ fun n t => ?_)⟩
  exact congrArg (fun z => z.1.1) (hy n t)

/-! ### Restriction is an isofibration -/

/-- The infinity-categories of coCartesian sections. -/
theorem quasicategory_sectionsFunctor_obj [InnerFibration q] (L : (Over K)ᵒᵖ) :
    Quasicategory ((sectionsFunctor q).obj L) :=
  quasicategory_coCartesianSections_point q _

/-- Restriction of sections along an inclusion, into sections over the restricted map, is an inner
fibration. -/
theorem innerFibration_of_comp_ι {L : SSet.{u}} {R : L.Subcomplex} {b : L ⊗ Δ[0] ⟶ K}
    {b' : (R : SSet.{u}) ⊗ Δ[0] ⟶ K} (hb : R.ι ▷ Δ[0] ≫ b = b') (hq : InnerFibration q)
    (F : (coCartesianSections q b : SSet.{u}) ⟶ coCartesianSections q b')
    (hF : F ≫ (coCartesianSections q b').ι =
      (coCartesianSections q b).ι ≫ (MonoidalClosed.pre R.ι).app X ▷ Δ[0]) :
    InnerFibration F := by
  subst hb
  obtain rfl : F = coCartesianSectionsRestrict q b R.ι := by
    rw [← cancel_mono (coCartesianSections q (R.ι ▷ Δ[0] ≫ b)).ι, hF, coCartesianSectionsRestrict,
      Subcomplex.lift_ι]
  exact innerFibration_coCartesianSectionsRestrict hq

/-- Restriction of sections along a monomorphism is an inner fibration. -/
theorem innerFibration_sectionsFunctor_map (hq : InnerFibration q) {A B : Over K} (g : A ⟶ B)
    [Mono g.left] : InnerFibration ((sectionsFunctor q).map g.op) := by
  rw [innerFibration_iff]
  let R := Subcomplex.range g.left
  let e : A.left ⟶ (R : SSet.{u}) := Subfunctor.toRange g.left
  have : IsIso e := by dsimp [e]; infer_instance
  have he : e ≫ R.ι = g.left := Subfunctor.toRange_ι _
  let gR : Over.mk (R.ι ≫ B.hom) ⟶ B := Over.homMk R.ι
  let eA : A ⟶ Over.mk (R.ι ≫ B.hom) := Over.homMk e (by
    change e ≫ R.ι ≫ B.hom = A.hom
    rw [← Category.assoc, he, Over.w])
  have : IsIso ((Over.forget K).map eA) := ‹IsIso e›
  have : IsIso eA := isIso_of_reflects_iso eA (Over.forget K)
  have hg : g = eA ≫ gR := Over.OverMorphism.ext he.symm
  rw [hg, op_comp, Functor.map_comp]
  exact MorphismProperty.comp_mem _ _ _
    (innerFibration_of_comp_ι (q := q) (whiskerRight_fst_assoc R.ι _ B.hom) hq
      ((sectionsFunctor q).map gR.op) (Subcomplex.lift_ι _ (range_sectionsFunctorMap_le q gR))).mem
    (MorphismProperty.of_isIso innerFibrations ((sectionsFunctor q).map eA.op))

/-- A family on a cylinder with coCartesian edges along the shape and coCartesian components
sends all edges to coCartesian edges. -/
theorem preservesMarked_univ_of_components (hq : IsCoCartesianFibration q) {L : SSet.{u}}
    (G : L ⊗ Δ[1] ⟶ X)
    (h₁ : ∀ (l : L _⦋1⦌) (y : (Δ[1] : SSet.{u}) _⦋0⦌),
      IsCoCartesianEdge q (G.app _ (l, (Δ[1] : SSet.{u}).σ 0 y)))
    (hc : ∀ k : L _⦋0⦌, IsCoCartesianEdge q
      (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ G))) :
    Straightening.PreservesMarked (Set.univ : Set (L _⦋1⦌)) q G := by
  rintro ⟨l, t⟩ -
  by_cases ht : stdSimplex.asOrderHom t 0 = stdSimplex.asOrderHom t 1
  · have : t = (Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm (stdSimplex.asOrderHom t 0)) := by
      refine SSet.stdSimplex.ext _ _ fun i => ?_
      fin_cases i
      exacts [rfl, ht.symm]
    rw [this]
    exact h₁ l _
  · obtain rfl : t = SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})) := by
      refine SSet.stdSimplex.ext _ _ fun i => ?_
      have hv : ∀ a b : Fin 2, a ≤ b → ¬ a = b → a = 0 ∧ b = 1 := by decide
      obtain ⟨h, h'⟩ := hv _ _
        ((stdSimplex.asOrderHom t).monotone (show (0 : Fin 2) ≤ 1 by decide)) ht
      fin_cases i
      exacts [h, h']
    let ι₀₁ : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 _)
    let w : X _⦋2⦌ := G.app _ (L.σ 1 l, (Δ[1] : SSet.{u}).σ 0 ι₀₁)
    have hw : ∀ i : Fin 3, X.δ i w =
        G.app _ (L.δ i (L.σ 1 l), (Δ[1] : SSet.{u}).δ i ((Δ[1] : SSet.{u}).σ 0 ι₀₁)) :=
      fun i => (δ_naturality_apply G i _).symm
    have h : IsCoCartesianEdge q (X.δ 1 w) := by
      refine Straightening.isCoCartesianEdge_long hq w ?_ ?_
      · rw [hw]
        refine (congrArg (IsCoCartesianEdge q) (congrArg (G.app _) (Prod.ext ?_ ?_))).mpr
          (h₁ l (stdSimplex.obj₀Equiv.symm 0))
        · exact δ_comp_σ_succ_apply (1 : Fin 2) l
        · exact SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl
      · rw [hw]
        refine (congrArg (IsCoCartesianEdge q) ?_).mpr (hc (L.δ 0 l))
        rw [component_eq_app_σ]
        refine congrArg (G.app _) (Prod.ext ?_ ?_)
        · exact ConcreteCategory.congr_hom
            (SimplicialObject.δ_comp_σ_of_le L (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl) l
        · exact δ_comp_σ_self_apply (0 : Fin 2) ι₀₁
    rw [hw] at h
    refine (congrArg (IsCoCartesianEdge q) (congrArg (G.app _) (Prod.ext ?_ ?_))).mp h
    · exact δ_comp_σ_self_apply (1 : Fin 2) l
    · exact δ_comp_σ_succ_apply (0 : Fin 2) ι₀₁

/-- The component of an invertible edge of sections is coCartesian. -/
theorem isCoCartesianEdge_component_of_invStruct (hq : IsCoCartesianFibration q) {L : SSet.{u}}
    {b : L ⟶ K} {x y : (coCartesianSections q (fst L (Δ[0] : SSet.{u}) ≫ b) : SSet.{u}) _⦋0⦌}
    (f : Edge x y) (hf : Nonempty f.InvStruct) (k : L _⦋0⦌) :
    IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫
      MonoidalClosed.uncurry (SSet.yonedaEquiv.symm f.edge ≫
        (coCartesianSections q (fst L (Δ[0] : SSet.{u}) ≫ b)).ι ≫ fst _ _))) := by
  have e : SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫
      MonoidalClosed.uncurry (SSet.yonedaEquiv.symm f.edge ≫
        (coCartesianSections q (fst L (Δ[0] : SSet.{u}) ≫ b)).ι ≫ fst _ _)) =
      (f.map (coCartesianSectionsEval q (fst L (Δ[0] : SSet.{u}) ≫ b) k)).edge := by
    rw [MonoidalClosed.uncurry_natural_left, ← comp_lift_const_assoc, SSet.yonedaEquiv_comp]
    exact congrArg ((coCartesianSectionsEval q _ k).app _) (SSet.yonedaEquiv.apply_symm_apply _)
  rw [e]
  refine Straightening.isCoCartesianEdge_of_vertical_invertible hq _
    ((hf.map fun I => I.map (coCartesianSectionsEval q (fst L (Δ[0] : SSet.{u}) ≫ b) k)).elim
      fun I => ⟨_, _, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩) (s := b.app _ k) ?_
  have h := coCartesianSectionsEval_comp q (fst L (Δ[0] : SSet.{u}) ≫ b) k
  rw [lift_fst_assoc, const_comp] at h
  rw [Edge.map_edge]
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋1⦌)) f.edge
  rw [NatTrans.comp_app_apply, const_app_one] at h₁
  exact h₁

/-- Invertible edges of sections lift along restriction to a monomorphism. -/
theorem exists_invertible_lift_of_comp_ι (hq : IsCoCartesianFibration q) {L L' : SSet.{u}}
    (i : L' ⟶ L) [Mono i] {b : L ⟶ K} {b' : L' ⟶ K} (hb : i ≫ b = b')
    (F : (coCartesianSections q (fst L (Δ[0] : SSet.{u}) ≫ b) : SSet.{u}) ⟶
      coCartesianSections q (fst L' (Δ[0] : SSet.{u}) ≫ b'))
    (hF : F ≫ (coCartesianSections q (fst L' (Δ[0] : SSet.{u}) ≫ b')).ι =
      (coCartesianSections q (fst L (Δ[0] : SSet.{u}) ≫ b)).ι ≫
        (MonoidalClosed.pre i).app X ▷ Δ[0])
    {x : (coCartesianSections q (fst L (Δ[0] : SSet.{u}) ≫ b) : SSet.{u}) _⦋0⦌}
    {y : (coCartesianSections q (fst L' (Δ[0] : SSet.{u}) ≫ b') : SSet.{u}) _⦋0⦌}
    (f : Edge (F.app _ x) y) (hf : Nonempty f.InvStruct) :
    ∃ (x' : (coCartesianSections q (fst L (Δ[0] : SSet.{u}) ≫ b) : SSet.{u}) _⦋0⦌)
      (e : Edge x x'), Nonempty e.InvStruct ∧ F.app _ e.edge = f.edge := by
  have := hq.1
  let U := MonoidalClosed.uncurry
    ((coCartesianSections q (fst L (Δ[0] : SSet.{u}) ≫ b)).ι ≫ fst _ _)
  let U' := MonoidalClosed.uncurry
    ((coCartesianSections q (fst L' (Δ[0] : SSet.{u}) ≫ b')).ι ≫ fst _ _)
  have hfam : L' ◁ F ≫ U' = i ▷ _ ≫ U := by
    simp only [U, U']
    rw [← MonoidalClosed.uncurry_natural_left, reassoc_of% hF, whiskerRight_fst,
      ← MonoidalClosed.uncurry_pre_app, Category.assoc]
  let φ : L' ⊗ Δ[1] ⟶ X := MonoidalClosed.uncurry (SSet.yonedaEquiv.symm f.edge ≫
    (coCartesianSections q (fst L' (Δ[0] : SSet.{u}) ≫ b')).ι ≫ fst _ _)
  have hφU : φ = L' ◁ SSet.yonedaEquiv.symm f.edge ≫ U' := MonoidalClosed.uncurry_natural_left _ _
  let ξ : L ⟶ X := lift (𝟙 L) (SSet.const x) ≫ U
  have hξ : ξ ≫ q = b := by
    have h := uncurry_coCartesianFamilies_comp
      (𝟙 (coCartesianSections q (fst L (Δ[0] : SSet.{u}) ≫ b) : SSet.{u}))
    rw [Category.id_comp, Category.id_comp] at h
    refine (Category.assoc _ _ _).trans ((congrArg (lift (𝟙 L) (SSet.const x) ≫ ·) h).trans ?_)
    rw [lift_whiskerLeft_assoc, lift_fst_assoc, Category.id_comp]
  have hφ : φ ≫ q = i ▷ Δ[1] ≫ fst _ _ ≫ b := by
    refine (uncurry_coCartesianFamilies_comp _).trans ?_
    rw [whiskerLeft_fst_assoc, whiskerRight_fst_assoc, hb]
  have hφ₀ : ι₀ ≫ φ = i ≫ ξ := by
    ext d l
    let pd := SimplexCategory.const d.unop ⦋0⦌ 0
    have h₀ : (SSet.yonedaEquiv.symm f.edge).app d
        ((Δ[1] : SSet.{u}).map pd.op (stdSimplex.obj₀Equiv.symm 0)) =
        F.app d ((coCartesianSections q (fst L (Δ[0] : SSet.{u}) ≫ b) : SSet.{u}).map pd.op x) := by
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply, yonedaEquiv_symm_app_zero,
        f.src_eq]
    have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app hfam d)
      ((l, (coCartesianSections q (fst L (Δ[0] : SSet.{u}) ≫ b) : SSet.{u}).map pd.op x) :
        (L' ⊗ _).obj d)
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hφU d) _).trans ?_
    exact (congrArg (fun w => U'.app d (l, w)) h₀).trans h₂
  obtain ⟨G, hG, hGA, hG₀, hGc⟩ := hq.exists_coCartesian_homotopy_of_mono i ξ
    (fst _ _ ≫ b) φ (by rw [ι₀_fst_assoc, hξ]) hφ hφ₀
    (isCoCartesianEdge_component_of_invStruct hq f hf)
  have hξc : ∀ l, IsCoCartesianEdge q (ξ.app _ l) := fun l => by
    have h := isCoCartesianEdge_uncurry_coCartesianFamilies
      (𝟙 (coCartesianSections q (fst L (Δ[0] : SSet.{u}) ≫ b) : SSet.{u})) l x
    rw [Category.id_comp] at h
    refine (congrArg (IsCoCartesianEdge q) ?_).mp h
    exact congrArg (U.app _) (lift_id_const_app_one x l).symm
  have hG₁ : ∀ l, IsCoCartesianEdge q ((ι₁ ≫ G).app _ l) := fun l =>
    (Straightening.isCoCartesianEdge_iff_of_verticalHomotopy hq G b hG hGc l).1
      (hG₀.symm ▸ hξc l)
  have hM := preservesMarked_univ_of_components hq G (fun l y => by
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
    fin_cases j
    · refine (congrArg (IsCoCartesianEdge q) ?_).mp (hG₀.symm ▸ hξc l)
      exact congrArg (G.app _) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun _ => rfl))
    · refine (congrArg (IsCoCartesianEdge q) ?_).mp (hG₁ l)
      exact congrArg (G.app _) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun _ => rfl))) hGc
  have := Straightening.kanComplex_mapMarked (b := b) hq (Set.univ : Set (L _⦋1⦌))
  obtain ⟨j, hj, -⟩ := exists_hom_coCartesianFamilies (q := q)
    (g := fst L (Δ[0] : SSet.{u}) ≫ b) (Straightening.mapMarked.ev b q Set.univ)
    (stdSimplex.isTerminalObj₀.from _)
    (by rw [Straightening.mapMarked.ev_comp, whiskerLeft_fst_assoc])
    (fun e w => Straightening.mapMarked.ev_preserves Set.univ
      (e, (Straightening.mapMarked b Set.univ q : SSet.{u}).σ 0 w) (Or.inl (Set.mem_univ e)))
  let z := Straightening.mapMarked.curry b q Set.univ G hG hM
  have hh : MonoidalClosed.uncurry ((z ≫ j) ≫
      (coCartesianSections q (fst L (Δ[0] : SSet.{u}) ≫ b)).ι ≫ fst _ _) = G := by
    rw [Category.assoc, MonoidalClosed.uncurry_natural_left, hj,
      Straightening.mapMarked.whiskerLeft_curry_ev]
  have hGU : G = L ◁ (z ≫ j) ≫ U := hh.symm.trans (MonoidalClosed.uncurry_natural_left _ _)
  have hsrc : (coCartesianSections q (fst L (Δ[0] : SSet.{u}) ≫ b) : SSet.{u}).δ 1
      (SSet.yonedaEquiv (z ≫ j)) = x := by
    rw [← yonedaEquiv_symm_app_zero, Equiv.symm_apply_apply]
    have h₀ : SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ (z ≫ j) =
        (SSet.const x :
          (Δ[0] : SSet.{u}) ⟶ coCartesianSections q (fst L (Δ[0] : SSet.{u}) ≫ b)) := by
      refine coCartesianFamilies_hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      rw [Category.assoc, MonoidalClosed.uncurry_natural_left, hh,
        MonoidalClosed.uncurry_natural_left]
      ext d ⟨l, p⟩
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hG₀ d) l
    rw [const_comp] at h₀
    have h₁ := congrArg (fun r : (Δ[0] : SSet.{u}) ⟶ _ =>
      r.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) h₀
    simp only [const_app_zero] at h₁
    exact h₁
  have hmap : F.app _ (SSet.yonedaEquiv (z ≫ j)) = f.edge := by
    rw [← SSet.yonedaEquiv_comp]
    refine SSet.yonedaEquiv.symm.injective ?_
    rw [Equiv.symm_apply_apply]
    refine coCartesianFamilies_hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    refine Eq.trans ?_ hGA
    rw [hGU, MonoidalClosed.uncurry_natural_left, MonoidalCategory.whiskerLeft_comp,
      Category.assoc, hfam, whisker_exchange_assoc]
  refine ⟨_, Edge.mk (SSet.yonedaEquiv (z ≫ j)) hsrc rfl, ?_, hmap⟩
  obtain ⟨I⟩ := (Straightening.isInvertibleEdge_of_kan
    (Edge.mk' (SSet.yonedaEquiv z))).nonempty_invStruct
  exact ⟨(I.map j).ofEq (SSet.yonedaEquiv_comp z j).symm⟩

/-- **Restriction of coCartesian sections along a monomorphism is an isofibration.** -/
theorem isIsofibration_sectionsFunctor_map (hq : IsCoCartesianFibration q) {A B : Over K}
    (g : A ⟶ B) [Mono g.left] : IsIsofibration ((sectionsFunctor q).map g.op) :=
  have := hq.1
  ⟨quasicategory_sectionsFunctor_obj _, quasicategory_sectionsFunctor_obj _,
    innerFibration_sectionsFunctor_map hq.1 g, fun _ _ f hf =>
      exists_invertible_lift_of_comp_ι (b := B.hom) (b' := A.hom) hq g.left (Over.w g)
        ((sectionsFunctor q).map g.op)
        (Subcomplex.lift_ι _ (range_sectionsFunctorMap_le q g)) f hf⟩

/-- Restriction of coCartesian sections to the boundary of a simplex is an isofibration. -/
theorem isIsofibration_sectionsFunctor_boundary (hq : IsCoCartesianFibration q) {n : ℕ}
    (s : (Δ[n] : SSet.{u}) ⟶ K) :
    IsIsofibration ((sectionsFunctor q).map (boundaryOver s).op) :=
  have : Mono (boundaryOver s).left := inferInstanceAs (Mono ∂Δ[n].ι)
  isIsofibration_sectionsFunctor_map hq _

/-! ### Evaluation at the first vertex of a simplex -/

/-- The first vertex contracts the simplex. -/
theorem exists_contraction_first (n : ℕ) :
    ∃ c : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[n],
      ι₀ ≫ c = SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin (n + 1))) ∧ ι₁ ≫ c = 𝟙 _ ∧
      lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin (n + 1)))) (𝟙 Δ[1]) ≫ c =
        SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin (n + 1))) := by
  refine ⟨mapOfPair (a := n) (b := 1) (c := n) ⟨fun z => if z.2 = 0 then 0 else z.1, ?_⟩,
    ?_, ?_, ?_⟩
  · rintro ⟨i, s⟩ ⟨l, t⟩ ⟨hil, hst⟩
    dsimp only
    split_ifs with h₁ h₂ h₂
    · exact le_rfl
    · exact Fin.zero_le _
    · exact absurd (le_antisymm (h₂ ▸ hst) (Fin.zero_le _)) h₁
    · exact hil
  all_goals
    ext Δ x
    refine stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun i => ?_)))
  · change (if (0 : Fin 2) = 0 then (0 : Fin (n + 1)) else stdSimplex.asOrderHom x i) = 0
    exact if_pos rfl
  · change (if (1 : Fin 2) = 0 then (0 : Fin (n + 1)) else stdSimplex.asOrderHom x i) =
      stdSimplex.asOrderHom x i
    exact if_neg (by decide)
  · change (if _ then (0 : Fin (n + 1)) else 0) = 0
    exact ite_self _

/-- The evaluation of sections over a simplex at its first vertex. -/
noncomputable def sectionsEvalStart (q : X ⟶ K) {n : ℕ} (s : (Δ[n] : SSet.{u}) ⟶ K) :
    (sectionsFunctor q).obj (op (Over.mk s)) ⟶
      (fibre q (s.app _ (stdSimplex.obj₀Equiv.symm (0 : Fin (n + 1)))) : SSet.{u}) :=
  Subcomplex.lift (coCartesianSectionsEval q (sectionsBase (Over.mk s))
      (stdSimplex.obj₀Equiv.symm (0 : Fin (n + 1))))
    (range_le_fibre q _ _ (by
      rw [coCartesianSectionsEval_comp, lift_fst_assoc, const_comp]
      rfl))

/-- **Sections over a simplex are objects over its first vertex.** -/
theorem isEquivalence_sectionsEvalStart (hq : IsCoCartesianFibration q) {n : ℕ}
    (s : (Δ[n] : SSet.{u}) ⟶ K) : IsEquivalence (sectionsEvalStart q s) := by
  have := SSet.ChainColimit.quasicategory_stdSimplex.{u} n
  have := hq.1
  let v₀ : (Δ[n] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm (0 : Fin (n + 1))
  have sq := IsPullback.of_hasPullback q s
  have hp : IsCoCartesianFibration (pullback.snd q s) := hq.of_isPullback sq
  obtain ⟨ψ, hψ, hψι⟩ := exists_isIso_coCartesianSections_of_isPullback sq hq
    (fst (Δ[n] : SSet.{u}) Δ[0])
  have sq₀ := InfinityCat.isPullback_fibre_point q (s.app _ v₀)
  let π := stdSimplex.isTerminalObj₀.from (fibre q (s.app _ v₀) : SSet.{u})
  obtain ⟨t, ht₁, ht₂⟩ : ∃ t, t ≫ pullback.fst q s = (fibre q (s.app _ v₀)).ι ∧
      t ≫ pullback.snd q s = π ≫ lift (SSet.const v₀) (𝟙 Δ[0]) ≫ fst _ _ :=
    ⟨pullback.lift _ _ (by rw [fibre_ι_comp, lift_fst, Category.assoc, const_comp, comp_const]),
      pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  have sqF : IsPullback t π (pullback.snd q s)
      (lift (SSet.const v₀) (𝟙 (Δ[0] : SSet.{u})) ≫ fst _ _) := by
    refine IsPullback.of_right ?_ ht₂ sq
    rw [ht₁, lift_fst, const_comp]
    exact sq₀
  obtain ⟨c, hc₀, hc₁, hcv⟩ := exists_contraction_first.{u} n
  obtain ⟨e, -, he, herlp⟩ :=
    hp.exists_evaluation_trivialFibration_of_contraction hc₀ hc₁ hcv sqF
  let ψ' : (coCartesianSections (pullback.snd q s) (fst (Δ[n] : SSet.{u}) Δ[0]) : SSet.{u}) ⟶
    (sectionsFunctor q).obj (op (Over.mk s)) := ψ
  have : IsIso ψ' := hψ
  have hcomp : ψ' ≫ sectionsEvalStart q s = e := by
    rw [← cancel_mono (fibre q (s.app _ v₀)).ι]
    refine ((Category.assoc _ _ _).trans (congrArg (ψ' ≫ ·) (Subcomplex.lift_ι _ _))).trans ?_
    rw [← ht₁, reassoc_of% he, coCartesianSectionsEval]
    change ψ ≫ lift (SSet.const v₀) (𝟙 _) ≫ MonoidalClosed.uncurry _ = _
    rw [comp_lift_const_assoc, ← MonoidalClosed.uncurry_natural_left]
    refine congrArg (lift (SSet.const v₀) (𝟙 _) ≫ ·) ?_
    refine Eq.trans ?_ (MonoidalClosed.uncurry_natural_right
      ((coCartesianSections (pullback.snd q s) (fst (Δ[n] : SSet.{u}) Δ[0])).ι ≫ fst _ _)
      (pullback.fst q s))
    refine congrArg MonoidalClosed.uncurry ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fst _ _) hψι).trans ?_)
    rw [Category.assoc, whiskerRight_fst, Category.assoc]
  have := quasicategory_sectionsFunctor_obj (q := q) (op (Over.mk s))
  have : Quasicategory (Δ[0] : SSet.{u}) := SSet.ChainColimit.quasicategory_stdSimplex.{u} 0
  have := Straightening.innerFibration_of_isPullback sq₀ hq.1
  have : Quasicategory (fibre q (s.app _ v₀) : SSet.{u}) := quasicategory_of_innerFibration π
  refine isEquivalence_of_trivialFibration _ fun m => ?_
  have h : (MorphismProperty.monomorphisms SSet.{u}).rlp (inv ψ' ≫ e) :=
    MorphismProperty.comp_mem _ _ _ (MorphismProperty.of_isIso _ _) herlp
  rw [← hcomp, IsIso.inv_hom_id_assoc] at h
  exact h _ (MorphismProperty.monomorphisms.infer_property _)

end InfinityCat.CatLimits
