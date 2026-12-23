/-
Final diagrams under the action of the unit from final vertices of slices of objects over the
module colour.
-/
import Canon.Lemmas.InfinityCat.CoCartesianSlice
import Canon.Lemmas.InfinityCat.FullSubfamily
import Canon.Lemmas.InfinityCat.InnerFibrationInverse
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.RestrictionAdjoint
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.SlotSections

/-!
# Final diagrams under the action of the unit

The fixed chains and the cylinder on the slots generate the places of a diagram under an action
by an inner anodyne extension.  So the diagrams under an action are, up to a trivial fibration,
the slice under it of the sections on the slots, which are the objects over `b` along the
pushforward of pairs (Lurie, *Higher algebra*, 5.3.1).

## Main results

* `FieldTheoryResults.DefectTriple.IsUnitAction.pushesInto`: the pair of the action of the unit pushes
  forward to algebra vertices.
* `FieldTheoryResults.DefectTriple.exists_trivialFibration_comparisons`: the diagrams under an action are
  the slice of the sections on the slots.
* `FieldTheoryResults.DefectTriple.exists_isStronglyFinal_comparisons`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- A place of the cylinder forgets to its slot. -/
theorem Comparison.forget_cylinder {d : SimplexCategoryᵒᵖ} (x : (nerve ActionSlot.{u}).obj d)
    (t : (Δ[1] : SSet.{u}).obj d) :
    (nerveMap Comparison.forget.monotone.functor).app d (Comparison.cylinder.app d (x, t)) =
      (nerveMap ActionSlot.toNode.monotone.functor).app d x :=
  CategoryTheory.Functor.ext
    (fun i => (congrArg Comparison.forget (Comparison.cylinder_obj x t i) :))
    fun _ _ _ => Subsingleton.elim _ _

/-- The places of the cylinder have the index of their slots. -/
theorem Comparison.cylinder_index :
    Comparison.cylinder.{u} ≫ Comparison.index = fst _ _ ≫ ActionSlot.index :=
  SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ =>
    congrArg (fun y => ActionNode.indexNerve.app d y) (Comparison.forget_cylinder x t)

/-- The cylinder on a chain of slots of the module colour is fixed. -/
theorem Comparison.cylinder_mem_fixedChains {d : SimplexCategoryᵒᵖ}
    {x : (nerve ActionSlot.{u}).obj d} (hx : x ∈ ActionSlot.moduleChains.obj d)
    (t : (Δ[1] : SSet.{u}).obj d) :
    Comparison.cylinder.app d (x, t) ∈ Comparison.fixedChains.obj d :=
  Or.inr fun φ => by
    have h := congrArg Comparison.forget (Comparison.cylinder_obj x t (φ.toOrderHom 0))
    exact (congrArg ActionNode.IsModule h).mpr (hx φ)

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} {Alg : Set (V _⦋0⦌)} {b : V _⦋0⦌}
  {F₀ : nerve ActionNode.{u} ⟶ V}

/-- The pair of the unit action pushes forward along the projection away from the module colour
to an algebra vertex. -/
theorem IsUnitAction.pushesInto (hq : IsCoCartesianFibration q) (hAlg : IsPushforwardClosed q Alg)
    (h0 : ∀ x, q.app _ x = NFin.pt 0 → x ∈ Alg) (hF₀ : IsUnitAction q b F₀) :
    PushesInto q Alg (F₀.app _ (nerveEquiv.symm ((ActionSlot.pair : ActionSlot.{u}) : ActionNode.{u}))) := by
  intro e he hqe hce
  have := hq.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  let h : (⊥ : ActionNode.{u}) ≤ (ActionSlot.pair : ActionSlot.{u}) := bot_le
  let g : V _⦋1⦌ := F₀.app _ (edgeOfLE h)
  let φ : FinPtd.of.{u} 1 ⟶ FinPtd.of 2 := ActionNode.index.map (homOfLE h)
  have hqg : q.app _ g = ComposableArrows.mk₁ φ := by
    refine (congrArg (fun ψ => ψ.app _ (edgeOfLE h)) hF₀.over :).trans ?_
    refine ComposableArrows.ext₁ rfl rfl ?_
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  obtain ⟨σ, hσ₂, hσ₀, hσ⟩ := exists_triangle_over q g e
    ((δ_naturality_apply F₀ 0 (edgeOfLE h)).symm.trans ((congrArg (F₀.app _)
      (ComposableArrows.ext₀ rfl : (nerve ActionNode.{u}).δ 0 (edgeOfLE h) =
        nerveEquiv.symm ((ActionSlot.pair : ActionSlot.{u}) : ActionNode.{u}))).trans he.symm))
    (ComposableArrows.mk₂ φ (FinPtd.rho 2 0))
    ((nerve.δ₂_mk₂_eq _ _).trans hqg.symm) ((nerve.δ₀_mk₂_eq _ _).trans hqe.symm)
  have hl : IsCoCartesianEdge q (V.δ 1 σ) := IsCoCartesianEdge.long_of_triangle hq.1 σ
    (hσ₂.symm ▸ hF₀.coCartesian _) (hσ₀.symm ▸ hce)
  let z₁ : FinPtd.of.{u} 1 ⟶ FinPtd.of 0 := fun _ => none
  let z₂ : FinPtd.of.{u} 0 ⟶ FinPtd.of 1 := fun i => Fin.elim0 i
  have hql : q.app _ (V.δ 1 σ) = ComposableArrows.mk₁ (z₁ ≫ z₂) := by
    refine (δ_naturality_apply q 1 σ).trans ((congrArg (NFin.{u}.δ 1) hσ).trans ?_)
    refine (nerve.δ₁_mk₂_eq _ _).trans (congrArg ComposableArrows.mk₁ (funext fun i => ?_))
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    rfl
  obtain ⟨e₁, he₁, hqe₁, hce₁⟩ := hq.2 (V.δ 1 g) (ComposableArrows.mk₁ z₁)
    ((ComposableArrows.ext₀ rfl :
        (nerve FinPtd.{u}).δ 1 (ComposableArrows.mk₁ z₁) = nerveEquiv.symm (FinPtd.of 1)).trans
      ((δ_naturality_apply q 1 g).trans ((congrArg (NFin.{u}.δ 1) hqg).trans
        (ComposableArrows.ext₀ rfl :
          (nerve FinPtd.{u}).δ 1 (ComposableArrows.mk₁ φ) = nerveEquiv.symm (FinPtd.of 1)))).symm)
  obtain ⟨τ, hτ₂, hτ₁, hτ⟩ := hce₁.exists_two_simplex (V.δ 1 σ)
    ((δ_comp_δ_self_apply (i := 1) σ).trans ((congrArg (V.δ 1) hσ₂).trans he₁.symm))
    (ComposableArrows.mk₂ z₁ z₂) ((nerve.δ₂_mk₂_eq _ _).trans hqe₁.symm)
    ((nerve.δ₁_mk₂_eq _ _).trans hql.symm)
  have hc : IsCoCartesianEdge q (V.δ 0 τ) :=
    IsCoCartesianEdge.second_of_triangle hq.1 τ (hτ₂.symm ▸ hce₁) (hτ₁.symm ▸ hl)
  have hy : q.app _ (V.δ 1 (V.δ 0 τ)) = NFin.pt 0 := by
    rw [δ_naturality_apply, δ_naturality_apply, hτ]
    exact ComposableArrows.ext₀ rfl
  have hz : V.δ 0 (V.δ 0 τ) = V.δ 0 e := by
    rw [← hσ₀]
    refine (δ_comp_δ_self_apply (i := 0) τ).trans ((congrArg (V.δ 0) hτ₁).trans ?_)
    exact (δ_comp_δ_self_apply (i := 0) σ).symm
  exact hz ▸ hAlg _ hc (h0 _ hy)

/-- A chain of places of the module colour is sent to `b` by the action of the unit. -/
theorem IsUnitAction.app_of_isModule (hF₀ : IsUnitAction q b F₀) {d : SimplexCategoryᵒᵖ}
    {x : (nerve ActionNode.{u}).obj d} (hx : x ∈ ActionNode.moduleChains.obj d) :
    F₀.app d x = (SSet.const b : nerve ActionNode.{u} ⟶ V).app d x :=
  (congrArg (fun φ => φ.app d (⟨x, hx⟩ : (ActionNode.moduleChains.{u} : SSet.{u}).obj d))
    hF₀.module :)

/-- **Diagrams under an action are the slice of the sections on the slots under it.** -/
theorem exists_trivialFibration_comparisons [InnerFibration q] (hF₀ : IsUnitAction q b F₀)
    (x₀ : (slotSections q Alg b : SSet.{u}) _⦋0⦌)
    (hx₀ : x₀.1 = homVertexEquiv _ V (nerveMap ActionSlot.toNode.monotone.functor ≫ F₀)) :
    ∃ Φ : (comparisons q Alg F₀ : SSet.{u}) ⟶
        altSlice (SSet.const x₀ : (Δ[0] : SSet.{u}) ⟶ (slotSections q Alg b : SSet.{u})),
      SSet.trivialFibrations Φ := by
  let Y := slotSections q Alg b
  let C := comparisons q Alg F₀
  let fs : nerve ActionSlot.{u} ⟶ V := nerveMap ActionSlot.toNode.monotone.functor ≫ F₀
  let UC := uncurry C.ι
  let UY := uncurry Y.ι
  have hconst : ∀ T : SSet.{u}, nerve ActionSlot.{u} ◁ (SSet.const x₀ : T ⟶ (Y : SSet.{u})) ≫ UY =
      fst _ T ≫ fs := fun T => by
    simp only [UY]
    rw [← uncurry_natural_left, const_comp]
    refine (congrArg (fun v => uncurry (SSet.const v : T ⟶ _)) hx₀).trans ?_
    rw [← Monadicity.curry_fst_eq_const, uncurry_curry]
  have hfixed : ∀ {d : SimplexCategoryᵒᵖ} (x : (nerve Comparison.{u}).obj d) (y : (C : SSet.{u}).obj d),
      x ∈ Comparison.fixedChains.obj d → UC.app d (x, y) =
        F₀.app d ((nerveMap Comparison.forget.monotone.functor).app d x) := fun {d} x y hx =>
    congrArg (fun φ => φ.app d ((⟨x, hx⟩ : (Comparison.fixedChains.{u} : SSet.{u}).obj d), y))
      (whiskerRight_uncurry_relativeSections (q := q) (v := Comparison.index)
        (P := IsComparison q Alg) (m := Comparison.fixedChains.{u}.ι)
        (B := Comparison.fixedChains.ι ≫ nerveMap Comparison.forget.monotone.functor ≫ F₀))
  let K : nerve ActionSlot.{u} ⊗ ((C : SSet.{u}) ⊗ Δ[1]) ⟶ V :=
    lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ Comparison.cylinder) (snd _ _ ≫ fst _ _) ≫ UC
  have hKq : K ≫ q = fst _ _ ≫ ActionSlot.index := by
    simp only [K, UC]
    rw [Category.assoc, uncurry_relativeSections_comp, lift_fst_assoc, Category.assoc,
      Comparison.cylinder_index, lift_fst_assoc]
  have hKb : ActionSlot.moduleChains.ι ▷ _ ≫ K = fst _ _ ≫ SSet.const b := by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨⟨x, hx⟩, y, t⟩ => ?_
    refine (hfixed _ y (Comparison.cylinder_mem_fixedChains hx t)).trans
      (hF₀.app_of_isModule fun φ => ?_)
    exact (congrArg (fun z : (nerve ActionNode.{u}).obj d => (z.obj (φ.toOrderHom 0)).IsModule)
      (Comparison.forget_cylinder x t)).mpr (hx φ)
  have hK₀ : nerve ActionSlot.{u} ◁ ι₀ ≫ K = fst _ (C : SSet.{u}) ≫ fs := by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨x, y⟩ => ?_
    refine (hfixed _ y (Or.inl fun φ s e => ?_)).trans
      (congrArg (fun z => F₀.app d z) (Comparison.forget_cylinder x (endSimplex d 0)))
    exact Bool.false_ne_true (congrArg Prod.fst (WithBot.coe_inj.1
      ((Comparison.cylinder_obj x (endSimplex d 0) (φ.toOrderHom 0)).symm.trans e)))
  have hKP : ∀ v, IsSlotSection q Alg (lift (𝟙 _) (SSet.const v) ≫ K) := by
    rintro ⟨y, t⟩
    obtain ⟨ε, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    obtain rfl | rfl : ε = 0 ∨ ε = 1 := Fin.exists_fin_two.1 ⟨ε, rfl⟩
    · have e : lift (𝟙 _) (SSet.const y) ≫ nerve ActionSlot.{u} ◁ ι₀ ≫ K =
          lift (𝟙 _) (SSet.const x₀) ≫ UY := by
        rw [hK₀, lift_fst_assoc, Category.id_comp]
        have h := hconst (nerve ActionSlot.{u})
        refine Eq.trans ?_ (congrArg (lift (𝟙 _) (𝟙 _) ≫ ·) h).symm |>.trans ?_
        · rw [lift_fst_assoc, Category.id_comp]
        · rw [lift_whiskerLeft_assoc, Category.id_comp]
      exact (congrArg (IsSlotSection q Alg) e).mpr (relativeSections_vertex x₀).1
    · obtain ⟨h₁, h₂, h₃⟩ := (relativeSections_vertex y).1
      refine ⟨(congrArg (IsCoCartesianEdge q) ?_).mp h₁, (congrArg (IsCoCartesianEdge q) ?_).mp h₂,
        (congrArg (PushesInto q Alg) ?_).mp h₃⟩
      all_goals
        refine congrArg (fun z => UC.app _ (z, _)) (CategoryTheory.Functor.ext (fun i => ?_)
          fun _ _ _ => Subsingleton.elim _ _)
        exact ((Comparison.cylinder_obj _ _ i).trans (by fin_cases i <;> rfl)).symm
  let l : (C : SSet.{u}) ⊗ Δ[1] ⟶ (Y : SSet.{u}) :=
    Subcomplex.lift (curry K) (range_curry_le_relativeSections K hKq hKb hKP)
  have hl : nerve ActionSlot.{u} ◁ l ≫ UY = K := by
    simp only [l, UY]
    rw [← uncurry_natural_left, Subcomplex.lift_ι, uncurry_curry]
  obtain ⟨Φ, hΦ⟩ := altSlice.exists_map_of_cylinder (a := x₀) l
    ((cancel_mono Y.ι).1 (uncurry_injective (by
      rw [uncurry_natural_left, uncurry_natural_left, MonoidalCategory.whiskerLeft_comp_assoc]
      exact (congrArg (_ ≫ ·) hl).trans (hK₀.trans (hconst _).symm))))
  refine ⟨Φ, fun {T₀ T} i hi => ⟨fun {σ τ} sq => ?_⟩⟩
  have : Mono i := hi
  let c : T ⊗ Δ[1] ⟶ (Y : SSet.{u}) := τ ▷ Δ[1] ≫ altSlice.pointCylinder x₀
  let u : nerve ActionSlot.{u} ⊗ (T ⊗ Δ[1]) ⟶ V := nerve ActionSlot.{u} ◁ c ≫ UY
  let g : (nerve ActionSlot.{u} ⊗ Δ[1]) ⊗ T ⟶ V :=
    lift (fst _ _ ≫ fst _ _) (lift (snd _ _) (fst _ _ ≫ snd _ _)) ≫ u
  let f : (Comparison.fixedChains.{u} : SSet.{u}) ⊗ T ⟶ V :=
    fst _ _ ≫ Comparison.fixedChains.ι ≫ nerveMap Comparison.forget.monotone.functor ≫ F₀
  let f₀ : nerve Comparison.{u} ⊗ T₀ ⟶ V := nerve Comparison.{u} ◁ σ ≫ UC
  have hu₀ : nerve ActionSlot.{u} ◁ ι₀ ≫ u = fst _ T ≫ fs := by
    simp only [u]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc]
    have e : ι₀ ≫ c = SSet.const x₀ := by
      simp only [c]
      rw [ι₀_comp_assoc, altSlice.ι₀_pointCylinder, comp_const]
    rw [e]
    exact hconst T
  have hσ : ∀ {d : SimplexCategoryᵒᵖ} (x : (nerve ActionSlot.{u}).obj d) (y : T₀.obj d)
      (t : (Δ[1] : SSet.{u}).obj d),
      f₀.app d (Comparison.cylinder.app d (x, t), y) = u.app d (x, (i.app d y, t)) := by
    have e : σ ▷ Δ[1] ≫ l = i ▷ Δ[1] ≫ c := by
      simp only [c]
      rw [← hΦ, ← comp_whiskerRight_assoc, sq.w, comp_whiskerRight_assoc]
    intro d x y t
    refine (congrArg (fun φ => φ.app d (x, (σ.app d y, t))) hl).symm.trans ?_
    exact congrArg (fun φ => UY.app d (x, φ.app d (y, t))) e
  obtain ⟨F, hFq, hFf, hFg, hFi⟩ := exists_extension_of_pieces (q := q)
    Comparison.fixedChains.{u}.ι Comparison.cylinder
    Comparison.innerAnodyneExtensions_fixed_sup_cylinder Comparison.index i f g f₀
    (fun d x z y h => by
      obtain ⟨z, t⟩ := z
      obtain ⟨x, hx⟩ := x
      change x = Comparison.cylinder.app d (z, t) at h
      subst h
      rcases id hx with hx' | hx'
      · obtain rfl : t = endSimplex d 0 := SSet.stdSimplex.ext _ _ fun j => by
          by_contra hj
          have h1 : stdSimplex.asOrderHom t j = 1 :=
            Fin.eq_one_of_ne_zero (stdSimplex.asOrderHom t j) hj
          refine hx' (SimplexCategory.const ⦋0⦌ d.unop j) (z.obj j) ?_
          exact (Comparison.cylinder_obj z t j).trans
            (congrArg Comparison.place (Prod.ext (decide_eq_true h1) rfl))
        exact (congrArg (fun w => F₀.app d w) (Comparison.forget_cylinder z _)).trans
          (congrArg (fun φ => φ.app d (z, y)) hu₀).symm
      · have hz : z ∈ ActionSlot.moduleChains.obj d := fun φ =>
          (congrArg (fun w : (nerve ActionNode.{u}).obj d =>
            (w.obj (φ.toOrderHom 0)).IsModule) (Comparison.forget_cylinder z t)).mp (hx' φ)
        exact (hF₀.app_of_isModule fun φ => hx' φ).trans
          (slotSections_app_of_mem hz (c.app d (y, t))).symm)
    (by
      refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨⟨x, hx⟩, y⟩ => ?_
      exact hfixed x _ hx)
    (SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨⟨x, t⟩, y⟩ => hσ x y t)
    (by
      simp only [f]
      rw [Category.assoc, Category.assoc, Category.assoc, hF₀.over])
    (by
      simp only [g, u, UY]
      rw [Category.assoc, Category.assoc, uncurry_relativeSections_comp, whiskerLeft_fst_assoc,
        lift_fst_assoc, Category.assoc, Comparison.cylinder_index])
    (by
      simp only [f₀, UC]
      rw [Category.assoc, uncurry_relativeSections_comp, whiskerLeft_fst_assoc])
  have hgv : ∀ {d : SimplexCategoryᵒᵖ} (x : (nerve ActionSlot.{u}).obj d) (y : T.obj d)
      (t : (Δ[1] : SSet.{u}).obj d),
      F.app d (Comparison.cylinder.app d (x, t), y) = UY.app d (x, c.app d (y, t)) :=
    fun {d} x y t => congrArg (fun φ => φ.app d ((x, t), y)) hFg
  have hFP : ∀ t, IsComparison q Alg (lift (𝟙 _) (SSet.const t) ≫ F) := fun t => by
    let e₁ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
    let s₁ : nerve ActionSlot.{u} ⟶ nerve Comparison.{u} :=
      lift (𝟙 _) (SSet.const e₁) ≫ Comparison.cylinder
    have hs₁ : ∀ {d : SimplexCategoryᵒᵖ} (x : (nerve ActionSlot.{u}).obj d) i,
        (s₁.app d x).obj i = Comparison.place (true, x.obj i) := fun {d} x i =>
      Comparison.cylinder_obj x _ i
    have he : s₁ ≫ lift (𝟙 _) (SSet.const t) ≫ F =
        lift (𝟙 _) (SSet.const (c.app _ (t, e₁))) ≫ UY := by
      have hc : (SSet.const (c.app _ (t, e₁)) : nerve ActionSlot.{u} ⟶ _) =
          lift (SSet.const t) (SSet.const e₁) ≫ c := by
        refine (SSet.const_comp (X := nerve ActionSlot.{u}) (t, e₁) c).symm.trans ?_
        rfl
      refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
      refine Eq.trans ?_ (congrArg (fun φ => UY.app d (x, φ.app d x)) hc).symm
      exact hgv x _ _
    have h := (relativeSections_vertex (c.app _ (t, e₁))).1
    change IsActionPair q Alg (ActionSlot.legs ≫ lift (𝟙 _) (SSet.const _) ≫ UY) at h
    rw [← he] at h
    obtain ⟨h₁, h₂, h₃⟩ := h
    refine ⟨(congrArg (IsCoCartesianEdge q) ?_).mp h₁, (congrArg (IsCoCartesianEdge q) ?_).mp h₂,
      (congrArg (PushesInto q Alg) ?_).mp h₃⟩
    all_goals
      refine congrArg (fun z => (lift (𝟙 (nerve Comparison.{u})) (SSet.const t) ≫ F).app _ z)
        (CategoryTheory.Functor.ext (fun i => ?_) fun _ _ _ => Subsingleton.elim _ _)
      refine (hs₁ _ i).trans ?_
      fin_cases i <;> rfl
  let m : T ⟶ (C : SSet.{u}) :=
    Subcomplex.lift (curry F) (range_curry_le_relativeSections F hFq hFf hFP)
  have hm : nerve Comparison.{u} ◁ m ≫ UC = F := by
    simp only [m, UC]
    rw [← uncurry_natural_left, Subcomplex.lift_ι, uncurry_curry]
  refine ⟨⟨m, (cancel_mono C.ι).1 (uncurry_injective ?_), altSlice.pointCylinder_hom_ext x₀ ?_⟩⟩
  · rw [uncurry_natural_left, uncurry_natural_left, MonoidalCategory.whiskerLeft_comp_assoc]
    exact (congrArg (_ ≫ ·) hm).trans hFi
  · rw [comp_whiskerRight_assoc, hΦ]
    refine (cancel_mono Y.ι).1 (uncurry_injective ?_)
    rw [uncurry_natural_left, uncurry_natural_left, MonoidalCategory.whiskerLeft_comp_assoc]
    refine (congrArg (_ ≫ ·) hl).trans (SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ ?_)
    rintro ⟨x, y, t⟩
    exact (congrArg (fun φ => φ.app d (Comparison.cylinder.app d (x, t), y)) hm :).trans (hgv x y t)

/-- **Final diagrams under the action of the unit.**  They come from final vertices of the slices
of objects over `b` along the pushforward of pairs. -/
theorem exists_isStronglyFinal_comparisons (hq : IsCoCartesianFibration q)
    (hAlg : IsPushforwardClosed q Alg) (h0 : ∀ x, q.app _ x = NFin.pt 0 → x ∈ Alg)
    (hb : q.app _ b = NFin.pt 1) (hF₀ : IsUnitAction q b F₀)
    (h : ∀ x, ∃ z : (altSlice (SSet.const x : (Δ[0] : SSet.{u}) ⟶
      overObjects (actionPairs.tensor q Alg b) ⟨b, (vertex_mem_fibre_iff q _ b).2 hb⟩)) _⦋0⦌,
        IsStronglyFinal z) :
    ∃ z : (comparisons q Alg F₀ : SSet.{u}) _⦋0⦌, IsStronglyFinal z := by
  have := hq.1
  let fs : nerve ActionSlot.{u} ⟶ V := nerveMap ActionSlot.toNode.monotone.functor ≫ F₀
  have hmem : Subcomplex.range (curry (fst _ Δ[0] ≫ fs)) ≤ slotSections q Alg b := by
    refine range_curry_le_relativeSections _ ?_ ?_ fun t => ?_
    · simp only [fs]
      rw [Category.assoc, Category.assoc, hF₀.over]
    · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨⟨x, hx⟩, y⟩ => ?_
      exact hF₀.app_of_isModule fun φ => hx φ
    · exact ⟨hF₀.coCartesian _, hF₀.coCartesian _, hF₀.pushesInto hq hAlg h0⟩
  let x₀ : (slotSections q Alg b : SSet.{u}) _⦋0⦌ :=
    (Subcomplex.lift _ hmem).app _ (stdSimplex.obj₀Equiv.symm 0)
  have hx₀ : x₀.1 = homVertexEquiv _ V fs := by
    change (curry (fst _ Δ[0] ≫ fs)).app _ _ = _
    rw [Monadicity.curry_fst_eq_const]
    rfl
  obtain ⟨Φ, hΦ⟩ := exists_trivialFibration_comparisons hF₀ x₀ hx₀
  obtain ⟨ρ, hρ⟩ := exists_trivialFibration_slotSections (Alg := Alg) hb
  obtain ⟨z, hz⟩ := h (ρ.app _ x₀)
  have hπ := altSlice.trivialFibrations_postcomp hρ
    (const_comp x₀ ρ : (SSet.const x₀ : (Δ[0] : SSet.{u}) ⟶ _) ≫ ρ = SSet.const (ρ.app _ x₀))
  obtain ⟨sπ, hsπ⟩ := exists_section_of_trivialFibrations hπ
  obtain ⟨w, rfl⟩ : ∃ w, (altSlice.postcomp ρ (const_comp x₀ ρ)).app _ w = z :=
    ⟨sπ.app _ z, congrArg (fun φ => φ.app _ z) hsπ⟩
  obtain ⟨sΦ, hsΦ⟩ := exists_section_of_trivialFibrations hΦ
  obtain ⟨v, rfl⟩ : ∃ v, Φ.app _ v = w := ⟨sΦ.app _ w, congrArg (fun φ => φ.app _ w) hsΦ⟩
  exact ⟨v, IsStronglyFinal.of_trivialFibration hΦ (IsStronglyFinal.of_trivialFibration hπ hz)⟩

end FieldTheoryResults.DefectTriple

end
