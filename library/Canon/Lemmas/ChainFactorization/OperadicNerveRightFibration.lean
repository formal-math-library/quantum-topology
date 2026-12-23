/-
Functors that forget a discrete structure, and right fibrations of operadic nerves.
-/
import Canon.InfinityCat.Cofinal
import Canon.Lemmas.ChainFactorization.OperadicNerveFunctorMonoidal
import Canon.Lemmas.InfinityCat.CoherentJointLift
import Canon.Lemmas.InfinityCat.OperadicNerveFibreOver
import Canon.Lemmas.InfinityCat.OperadicNerveSingle

/-!
# Forgetting a discrete structure is a right fibration

Let `G` be a functor that forgets a structure which restricts along every morphism, and such that
the morphisms that keep the structures are a union of components of all morphisms.  Then the map of
operadic nerves that `G` gives is a right fibration on the objects over the pointed set `⟨1⟩`.

## Main definitions and results

* `ChainFactorization.ForgetsDiscrete G`: the condition on the functor.
* `ChainFactorization.isRightFibration_of_comp`: the right fibration.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory Opposite SSet Topology InfinityCat
  InfinityCat.OperadicNerve

noncomputable section

namespace ChainFactorization

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {C' : Type (u + 1)} [Category.{u} C'] [∀ X Y : C', TopologicalSpace (X ⟶ Y)]

/-- The functor `G` *forgets a discrete structure that restricts*: the morphisms that keep the
structures are open and closed among all morphisms, the structure of the target of a morphism
restricts to its source, and a morphism keeps the structures if its composite with one that keeps
them does so. -/
structure ForgetsDiscrete (G : C ⥤ C') : Prop where
  isOpenEmbedding : ∀ X Y : C, IsOpenEmbedding (G.map : (X ⟶ Y) → _)
  isClosed_range : ∀ X Y : C, IsClosed (Set.range (G.map : (X ⟶ Y) → _))
  exists_lift : ∀ (Y : C) {X' : C'} (g : X' ⟶ G.obj Y), ∃ (X : C) (f : X ⟶ Y),
    (⟨G.obj X, G.map f⟩ : Σ W, W ⟶ G.obj Y) = ⟨X', g⟩
  of_comp : ∀ {X Y Z : C} (g : G.obj X ⟶ G.obj Y) (f : Y ⟶ Z) (h : X ⟶ Z), G.map h = g ≫ G.map f →
    ∃ k : X ⟶ Y, G.map k = g

variable {U' : C' ⥤ Type u} {hC' : ∀ X Y Z : C', Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {G : C ⥤ C'} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}

omit [∀ X Y : C, TopologicalSpace (X ⟶ Y)] [∀ X Y : C', TopologicalSpace (X ⟶ Y)] in
/-- A functor keeps disjointness for the sets that underlie its values. -/
theorem keepsDisjoint_comp (G : C ⥤ C') (U' : C' ⥤ Type u) : KeepsDisjoint (G ⋙ U') U' G :=
  ⟨fun _ h => h, fun _ _ h => h⟩

variable (G) in
/-- The functor that `G` gives on finite families. -/
abbrev families : Fam (G ⋙ U') hC ⥤ Fam U' hC' :=
  familyFunctor (keepsDisjoint_comp G U')

/-- What a morphism of families does with a member comes from structured objects when the morphism
of the two members does. -/
theorem mem_range_componentMap {X Y : Fam (G ⋙ U') hC} {i : Fin X.1}
    {c : Fam.Component (familyObj (U' := U') (hC' := hC') G X) (familyObj G Y) i} :
    c ∈ Set.range (componentMap (U' := U') (hC' := hC') G : Fam.Component X Y i → _) ↔
      ∀ j g, c = Sum.inr ⟨j, g⟩ → ∃ f : X.2 i ⟶ Y.2 j, G.map f = g := by
  constructor
  · rintro ⟨c, rfl⟩ j g h
    obtain ⟨f, -, hf⟩ := exists_of_componentMap_eq_inr h
    exact ⟨f, hf⟩
  · intro h
    rcases c with c | ⟨j, g⟩
    · exact ⟨Sum.inl c, rfl⟩
    · obtain ⟨f, rfl⟩ := h j g rfl
      exact ⟨Sum.inr ⟨j, f⟩, rfl⟩

/-- A morphism of families comes from structured objects when all its components do. -/
theorem mem_range_families_map {X Y : Fam (G ⋙ U') hC}
    {F : (families (hC' := hC') G).obj X ⟶ (families G).obj Y} :
    F ∈ Set.range (fun f : X ⟶ Y => (families (hC' := hC') G).map f) ↔
      ∀ i, F.1 i ∈ Set.range (componentMap (U' := U') (hC' := hC') G :
        Fam.Component X Y i → _) := by
  constructor
  · rintro ⟨f, rfl⟩ i
    exact ⟨f.1 i, rfl⟩
  · intro h
    choose c hc using h
    refine ⟨⟨c, fun i j f h => ?_, fun i i' j f f' hii' h h' => ?_⟩, Subtype.ext (funext hc)⟩
    · exact F.2.1 i j (G.map f) ((hc i).symm.trans (congrArg (componentMap G) h))
    · exact F.2.2 i i' j (G.map f) (G.map f') hii' ((hc i).symm.trans (congrArg (componentMap G) h))
        ((hc i').symm.trans (congrArg (componentMap G) h'))

variable (hG : ForgetsDiscrete G) {X Y : Fam (G ⋙ U') hC}

include hG

theorem isOpenEmbedding_componentMap (i : Fin X.1) :
    IsOpenEmbedding (componentMap (U' := U') (hC' := hC') G : Fam.Component X Y i → _) := by
  have h : IsOpenEmbedding (Sigma.map id fun _ => G.map :
      (Σ j : Fin Y.1, X.2 i ⟶ Y.2 j) → Σ j : Fin Y.1, G.obj (X.2 i) ⟶ G.obj (Y.2 j)) :=
    (isOpenEmbedding_sigmaMap Function.injective_id).2 fun j => hG.isOpenEmbedding _ _
  exact .of_continuous_injective_isOpenMap (continuous_id.sumMap h.continuous)
    (Function.injective_id.sumMap h.injective) (IsOpenMap.id.sumMap h.isOpenMap)

theorem isClosed_range_componentMap (i : Fin X.1) :
    IsClosed (Set.range (componentMap (U' := U') (hC' := hC') G : Fam.Component X Y i → _)) := by
  refine isClosed_sum_iff.2 ⟨?_, isClosed_sigma_iff.2 fun j => ?_⟩
  · convert isClosed_univ
    exact Set.eq_univ_of_forall fun c => ⟨Sum.inl c, rfl⟩
  · refine (congrArg IsClosed (Set.ext fun g => ?_)).mpr (hG.isClosed_range (X.2 i) (Y.2 j))
    refine mem_range_componentMap.trans ⟨fun h => h j g rfl, fun h j' g' e => ?_⟩
    obtain ⟨rfl, e⟩ := Sigma.mk.inj (Sum.inr.inj e)
    exact eq_of_heq e ▸ h

theorem isInducing_families_map :
    IsInducing fun f : X ⟶ Y => (families (hC' := hC') G).map f :=
  IsInducing.subtypeVal.of_comp_iff.1
    ((IsInducing.piMap fun i => (isOpenEmbedding_componentMap hG i).isInducing).comp .subtypeVal)

theorem isClopen_range_families_map :
    IsClopen (Set.range fun f : X ⟶ Y => (families (hC' := hC') G).map f) := by
  have h : (Set.range fun f : X ⟶ Y => (families (hC' := hC') G).map f) =
      ⋂ i, (fun F => F.1 i) ⁻¹' Set.range (componentMap (U' := U') (hC' := hC') G) :=
    Set.ext fun F => mem_range_families_map.trans (by rw [Set.mem_iInter]; exact Iff.rfl)
  rw [h]
  exact isClopen_iInter_of_finite fun i => IsClopen.preimage
    ⟨isClosed_range_componentMap hG i, (isOpenEmbedding_componentMap hG i).isOpen_range⟩
    ((continuous_apply i).comp continuous_subtype_val)

theorem injective_families_map :
    Function.Injective fun f : X ⟶ Y => (families (hC' := hC') G).map f := fun _ _ h =>
  Subtype.ext (funext fun i => (isOpenEmbedding_componentMap (hC' := hC') hG i).injective
    (congrFun (congrArg Subtype.val h) i))

omit hG

variable {hcont : ∀ X Y : C, Continuous fun f : X ⟶ Y => G.map f}

variable (G hcont) in
/-- The simplicial functor that `G` gives on finite families. -/
abbrev enrichedFamilies : EnrichedFunctor SSet.{u} (Fam (G ⋙ U') hC) (Fam U' hC') :=
  familyEnrichedFunctor (keepsDisjoint_comp G U') hcont

theorem simplexMap_enrichedFamilies_map {d : SimplexCategoryᵒᵖ} (p : (sHom X Y).obj d) (t) :
    Fam.simplexMap (((enrichedFamilies (hC' := hC') G hcont).map X Y).app d p) t =
      (families G).map (Fam.simplexMap p t) :=
  rfl

include hG

/-- A continuous family of morphisms of families lifts to structured objects when its members
do. -/
theorem lifts_iff {d : SimplexCategoryᵒᵖ}
    {g : Unit → (sHom ((enrichedFamilies (hC' := hC') G hcont).obj X)
      ((enrichedFamilies G hcont).obj Y)).obj d} :
    CoherentNerve.Lifts (fun _ : Unit => enrichedFamilies G hcont) g ↔
      ∀ t, Fam.simplexMap (g ()) t ∈
        Set.range fun f : X ⟶ Y => (families (hC' := hC') G).map f := by
  constructor
  · rintro ⟨p, hp⟩ t
    exact ⟨_, (simplexMap_enrichedFamilies_map (hcont := hcont) p t).symm.trans (by rw [hp])⟩
  · intro h
    choose q hq using h
    have hc : Continuous q := (isInducing_families_map hG).continuous_iff.2
      ((Fam.simplexMap (g ())).continuous.congr fun t => (hq t).symm)
    refine ⟨(TopCat.toSSetObjEquiv (TopCat.of (X ⟶ Y)) d).symm ⟨q, hc⟩, fun _ =>
      Fam.simplexMap_injective (ContinuousMap.ext fun t => ?_)⟩
    rw [simplexMap_enrichedFamilies_map]
    exact (congrArg (families G).map (congrFun (congrArg _
      (Fam.simplexMap_toSSetObjEquiv_symm ⟨q, hc⟩)) t)).trans (hq t)

/-- Whether a continuous family of morphisms lifts is decided by any of its restrictions. -/
theorem lifts_of_map {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    {g : Unit → (sHom ((enrichedFamilies (hC' := hC') G hcont).obj X)
      ((enrichedFamilies G hcont).obj Y)).obj d}
    (h : CoherentNerve.Lifts (fun _ : Unit => enrichedFamilies G hcont)
      fun a => (sHom _ _).map θ (g a)) :
    CoherentNerve.Lifts (fun _ : Unit => enrichedFamilies (hC := hC) G hcont) g := by
  have : PreconnectedSpace (stdSimplex ℝ (Fin (d.unop.len + 1))) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ _).isPreconnected
  have hS := (isClopen_range_families_map (hC' := hC') (X := X) (Y := Y) hG).preimage
    (Fam.simplexMap (g ())).continuous
  have t : stdSimplex ℝ (Fin (d'.unop.len + 1)) := ⟨_, single_mem_stdSimplex ℝ 0⟩
  exact (lifts_iff hG).2 fun s => (hS.eq_univ ⟨_, (lifts_iff hG).1 h t⟩ ▸ Set.mem_univ s :)

/-- The first of two composable continuous families of morphisms of families lifts when the second,
which discards no member, and the composite do. -/
theorem lifts_of_sComp {Z : Fam (G ⋙ U') hC} {d : SimplexCategoryᵒᵖ}
    {g : Unit → (sHom ((enrichedFamilies (hC' := hC') G hcont).obj X)
      ((enrichedFamilies G hcont).obj Y)).obj d}
    {g' : Unit → (sHom ((enrichedFamilies (hC' := hC') G hcont).obj Y)
      ((enrichedFamilies G hcont).obj Z)).obj d}
    (hg' : ∀ t i, Fam.Hom.index (Fam.simplexMap (g' ()) t) i ≠ none)
    (h' : CoherentNerve.Lifts (fun _ : Unit => enrichedFamilies G hcont) g')
    (h : CoherentNerve.Lifts (fun _ : Unit => enrichedFamilies G hcont) fun a =>
      CoherentNerve.sComp (g a) (g' a)) :
    CoherentNerve.Lifts (fun _ : Unit => enrichedFamilies (hC := hC) G hcont) g := by
  refine (lifts_iff hG).2 fun t => mem_range_families_map.2 fun i => ?_
  obtain ⟨f', hf'⟩ := (lifts_iff hG).1 h' t
  obtain ⟨f, hf⟩ := (lifts_iff hG).1 h t
  rw [Fam.simplexMap_sComp] at hf
  refine mem_range_componentMap.2 fun j φ hφ => ?_
  rcases hj : f'.1 j with c | ⟨k, ψ⟩
  · refine (hg' t j ?_).elim
    rw [← hf']
    exact Fam.Hom.index_of_eq_inl _ (congrArg (componentMap G) hj)
  have h₁ : componentMap (hC' := hC') G (f.1 i) = Sum.inr ⟨k, φ ≫ G.map ψ⟩ := by
    refine (congrFun (congrArg Subtype.val hf) i).trans ?_
    rw [← hf']
    change Fam.compComponent _ _ = _
    rw [hφ]
    change Sum.map id _ (componentMap G (f'.1 j)) = _
    rw [hj]
    rfl
  obtain ⟨χ, -, hχ⟩ := exists_of_componentMap_eq_inr h₁
  exact hG.of_comp φ ψ χ hχ

theorem exists_horn_fill {m l : ℕ} {k : Fin (m + 3)} (hk : 0 < k)
    (σ₀ : (Λ[m + 2, k] : SSet.{u + 1}) ⟶ OperadicNerve (G ⋙ U') hC)
    (τ : (Δ[m + 2] : SSet.{u + 1}) ⟶ OperadicNerve U' hC')
    (h : σ₀ ≫ operadicNerveMap (keepsDisjoint_comp G U') hcont = Λ[m + 2, k].ι ≫ τ)
    (hτ : τ ≫ proj U' hC' = SSet.const (NFin.pt l)) :
    ∃ σ : Δ[m + 2] ⟶ OperadicNerve (G ⋙ U') hC,
      Λ[m + 2, k].ι ≫ σ = σ₀ ∧ σ ≫ operadicNerveMap (keepsDisjoint_comp G U') hcont = τ := by
  have hov : IsOver l (SSet.yonedaEquiv τ) := isOver_of_mem_ofSimplex (by
    rw [← SSet.yonedaEquiv_comp, hτ]
    exact ⟨_, rfl⟩)
  obtain ⟨σ, h₁, h₂⟩ := CoherentNerve.exists_horn_fill_of_lifts
    (G := fun _ : Unit => enrichedFamilies (hC := hC) (hC' := hC') G hcont) hk
    (fun X Y d p q h => Fam.simplexMap_injective (ContinuousMap.ext fun t =>
      injective_families_map (hC' := hC') hG (congrArg (fun x => Fam.simplexMap x t) (h ()))))
    (fun _ X Y d p => ∀ t i, Fam.Hom.index (Fam.simplexMap p t) i ≠ none)
    (fun _ _ _ _ θ g _ h => lifts_of_map hG θ h)
    (fun _ _ _ _ g g' _ hg' h' h => lifts_of_sComp hG (hg' ()) h' h) σ₀ (fun _ => τ) (fun _ => h)
    (fun _ i j d s t a ha => Option.some_ne_none _ ((hov.index i j d s t a).symm.trans ha))
  exact ⟨σ, h₁, h₂ ()⟩

omit hG

/-- A vertex over the pointed set `⟨1⟩` is a single object. -/
theorem exists_eq_pt {U : C ⥤ Type u} (x : (underlying (proj U hC) : SSet.{u + 1}) _⦋0⦌) :
    ∃ M : C, x.1 = pt U hC M := by
  have h := (proj_app_vertex (family x.1)).symm.trans ((congrArg ((proj U hC).app _)
    (vertex_family x.1)).trans ((vertex_mem_fibre_iff _ _ _).1 x.2))
  obtain ⟨k, M, hk⟩ : ∃ (k : ℕ) (M : Fin k → C), family x.1 = ⟨k, M⟩ := ⟨_, _, rfl⟩
  obtain rfl : k = 1 := (congrArg Sigma.fst hk).symm.trans (NFin.pt_injective h)
  exact ⟨M 0, CoherentNerve.vertex_ext (hk.trans (congrArg (Sigma.mk 1)
    (funext fun i => congrArg M (Subsingleton.elim i 0))))⟩

/-- A morphism to an object is determined by its edge. -/
theorem eq_of_edge_single_eq {U : C ⥤ Type u}
    (hinj : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), Function.Injective (U.map f)) {M N N' : C} {g : N ⟶ M}
    {g' : N' ⟶ M} (h : edge ((Fam.single (U := U) (hC := hC) hinj).map g) =
      edge ((Fam.single (U := U) (hC := hC) hinj).map g')) :
    (⟨N, g⟩ : Σ N, N ⟶ M) = ⟨N', g'⟩ := by
  have hN := vertex_injective ((δ_one_edge _).symm.trans ((congrArg _ h).trans (δ_one_edge _)))
  obtain rfl : N = N' := congrFun (eq_of_heq (Sigma.mk.inj hN).2) 0
  have hg := congrFun (congrArg Subtype.val (edge_injective h)) (0 : Fin 1)
  exact Sigma.ext rfl (Sigma.mk.inj (Sum.inr.inj hg)).2

/-- The image of the edge of a morphism is the edge of its image. -/
theorem operadicNerveMap_app_edge_single
    (hinj : ∀ ⦃X Y : C'⦄ (f : X ⟶ Y), Function.Injective (U'.map f)) {M N : C} (g : N ⟶ M) :
    (operadicNerveMap (hC' := hC') (keepsDisjoint_comp G U') hcont).app _
        (edge ((Fam.single (U := G ⋙ U') (hC := hC) fun _ _ f => hinj (G.map f)).map g)) =
      edge ((Fam.single (U := U') (hC := hC') hinj).map (G.map g)) :=
  operadicNerveMap_app_edge _ _ _

include hG

/-- A morphism to a single object lifts to structured objects with a given lift of its end. -/
theorem exists_edge_lift (hinj : ∀ ⦃X Y : C'⦄ (f : X ⟶ Y), Function.Injective (U'.map f))
    (x : (underlying (proj (G ⋙ U') hC) : SSet.{u + 1}) _⦋0⦌)
    (ε : (underlying (proj U' hC') : SSet.{u + 1}) _⦋1⦌)
    (h : ((underlying (proj U' hC') : SSet.{u + 1}).δ 0 ε).1 =
      (operadicNerveMap (keepsDisjoint_comp G U') hcont).app _ x.1) :
    ∃ e : (underlying (proj (G ⋙ U') hC) : SSet.{u + 1}) _⦋1⦌,
      (underlying (proj (G ⋙ U') hC) : SSet.{u + 1}).δ 0 e = x ∧
        (operadicNerveMap (keepsDisjoint_comp G U') hcont).app _ e.1 = ε.1 := by
  obtain ⟨Y, hY⟩ := exists_eq_pt x
  obtain ⟨N, g, rfl⟩ := exists_eq_ofNerveUnderlying_app_mk₁ hinj ε (G.obj Y)
    (h.trans ((congrArg _ hY).trans (CoherentNerve.vertex_ext rfl)))
  obtain ⟨X, f, hf⟩ := hG.exists_lift Y g
  obtain ⟨rfl, hf⟩ := Sigma.mk.inj hf
  obtain rfl := eq_of_heq hf
  have hinj' : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), Function.Injective ((G ⋙ U').map f) :=
    fun _ _ f => hinj (G.map f)
  refine ⟨(ofNerveUnderlying hinj').app _ (ComposableArrows.mk₁ f),
    (δ_zero_ofNerveUnderlying_app_mk₁ hinj' f).trans (Subtype.ext hY.symm), ?_⟩
  rw [ofNerveUnderlying_app_mk₁, ofNerveUnderlying_app_mk₁]
  exact operadicNerveMap_app_edge_single hinj f

/-- Forgetting a discrete structure that restricts is a right fibration on the underlying
∞-categories. -/
theorem isRightFibration_of_comp (hinj : ∀ ⦃X Y : C'⦄ (f : X ⟶ Y), Function.Injective (U'.map f))
    {T : SSet.{u + 1}} {q : (underlying (proj (G ⋙ U') hC) : SSet.{u + 1}) ⟶ T}
    {r : T ⟶ OperadicNerve U' hC'} [Mono r] (hr : r ≫ proj U' hC' = SSet.const (NFin.pt 1))
    (h : q ≫ r = (underlying (proj (G ⋙ U') hC)).ι ≫
      operadicNerveMap (keepsDisjoint_comp G U') hcont) : IsRightFibration q := by
  intro m k hk σ₀ τ w
  suffices ∃ σ, Λ[m + 1, k].ι ≫ σ = σ₀ ∧ (σ ≫ q) ≫ r = τ ≫ r from
    this.imp fun _ h => ⟨h.1, (cancel_mono r).1 h.2⟩
  have hτ : (τ ≫ r) ≫ proj U' hC' = SSet.const (NFin.pt 1) := by
    rw [Category.assoc, hr, comp_const]
  obtain _ | m := m
  · obtain rfl : k = 1 := by fin_cases k <;> simp_all
    let v : (Λ[1, 1] : SSet.{u + 1}) _⦋0⦌ := horn.face 1 0 (by decide)
    let ε : Δ[1] ⟶ (underlying (proj U' hC') : SSet.{u + 1}) :=
      Subcomplex.lift (τ ≫ r) (range_le_fibre _ _ _ hτ)
    obtain ⟨e, he, hf⟩ := exists_edge_lift (hcont := hcont) hG hinj (σ₀.app _ v)
      (SSet.yonedaEquiv ε) (by
        refine Eq.trans ?_ (congrArg (fun φ => φ.app (op ⦋0⦌) (σ₀.app _ v)) h)
        exact (SSet.δ_naturality_apply (τ ≫ r) 0 (SSet.yonedaEquiv (𝟙 Δ[1]))).symm.trans
          (congrArg (fun φ => r.app _ (φ.app (op ⦋0⦌) v)) w).symm)
    refine ⟨SSet.yonedaEquiv.symm e, horn.hom_ext _ _ fun j hj => ?_, ?_⟩
    · obtain rfl : j = 0 := by fin_cases j <;> simp_all
      rw [← horn.yonedaEquiv_ι, ← SSet.yonedaEquiv_comp, ← Category.assoc, horn.ι_ι,
        stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, he, horn.yonedaEquiv_ι]
    · apply SSet.yonedaEquiv.injective
      rw [Category.assoc, h, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact hf
  · obtain ⟨σ, h₁, h₂⟩ := exists_horn_fill (hcont := hcont) hG hk
      (σ₀ ≫ (underlying (proj (G ⋙ U') hC)).ι) (τ ≫ r)
      (by rw [Category.assoc, ← h, ← Category.assoc, w, Category.assoc]) hτ
    refine ⟨Subcomplex.lift σ (range_le_fibre _ _ _ ?_), ?_, ?_⟩
    · rw [← operadicNerveMap_comp_proj (hC' := hC') (keepsDisjoint_comp G U') hcont,
        ← Category.assoc, h₂, hτ]
    · rw [← cancel_mono (underlying (proj (G ⋙ U') hC)).ι]
      exact h₁
    · rw [Category.assoc, h]
      exact h₂

end ChainFactorization
