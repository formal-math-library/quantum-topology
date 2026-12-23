import Canon.AlgebraicTopology.Quasicategory.Algebra.LeftModule.Free

section

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace SSet

variable {O : SSet.{u}}

/-- A simplex that lies in `largestWith _ n R` has property `R`. -/
private lemma of_mem_largestWith {K : SSet.{u}} {d : ℕ} {R : K _⦋d⦌ → Prop}
    {s : K _⦋d⦌} (hs : s ∈ (Subcomplex.largestWith K d R).obj (op ⦋d⦌)) :
    R s := by
  simp only [Set.mem_sUnion, Set.sSup_eq_sUnion, Subfunctor.sSup_obj,
    Subcomplex.largestWith] at hs
  obtain ⟨_, ⟨B, hB, rfl⟩, hsB⟩ := hs
  exact hB s hsB

/-- Conversely, in dimension `0` every vertex with property `R` belongs to
`largestWith _ 0 R`. -/
private lemma mem_largestWith_zero {K : SSet.{u}} {R : K _⦋0⦌ → Prop}
    {s : K _⦋0⦌} (hs : R s) :
    s ∈ (Subcomplex.largestWith K 0 R).obj (op ⦋0⦌) := by
  have hsub : Subcomplex.ofSimplex s ≤ Subcomplex.largestWith K 0 R := by
    refine le_sSup fun t ht => ?_
    rw [Subcomplex.mem_ofSimplex_obj_iff] at ht
    obtain ⟨b, rfl⟩ := ht
    obtain rfl : b = 𝟙 _ := Subsingleton.elim _ _
    simpa only [op_id, Functor.map_id_apply] using hs
  exact hsub _ (Subcomplex.mem_ofSimplex_obj s)

/-- Over an identity map, all edges are coCartesian. -/
private lemma isCocartesianEdge_id' {K : SSet.{u}} (a : K _⦋1⦌) :
    IsCocartesianEdge (𝟙 K) a :=
  fun _ _ b _ comm =>
    ⟨⟨⟨b, comm.w.symm.trans (Category.comp_id _), Category.comp_id _⟩⟩⟩

/-- A map `β : [a] → [b]` and `i ≤ j` give an edge `([b], i) → ([a], j)` of
`N(Δᵒᵖ × [1])`. -/
abbrev dEdge {a b : SimplexCategory} (β : a ⟶ b) {i j : Fin 2}
    (hij : i ≤ j) : deltaOpArrowNerve.{u} _⦋1⦌ :=
  ComposableArrows.mk₁ (AsSmall.up.map
    (Prod.mkHom (C := SimplexCategoryᵒᵖ) (D := Fin 2) (X₁ := op b) (X₂ := op a)
      (Y₁ := i) (Y₂ := j) β.op (homOfLE hij)))

/-- What inertness means for the edge `dEdge β`. -/
private lemma isLCutInertEdge_dEdge {a b : SimplexCategory} (β : a ⟶ b)
    {r s : Fin 2} (hrs : r ≤ s) :
    IsLCutInertEdge (dEdge.{u} β hrs) ↔
      SimplexCategory.IsInert β ∧
        (r = 0 → s = 0 → β.toOrderHom (Fin.last _) = Fin.last _) :=
  Iff.rfl

/-- The action edge `(a, m) → m` of `LM^⊗` has non-inert image in `N(Fin∗)`. -/
private lemma not_inert_act : ¬ FinPointed.inert
    (lmProj.{u}.app _ (lmEdge (LM.act 1))).down.hom := by
  intro hin
  have huniq : ∀ k : Fin 1, ∃! i, (LM.act 1).toAss.toFinPointed.hom.toFun i = some k := hin
  have ha : (LM.act 1).toAss.toFinPointed.hom.toFun (some (0 : Fin 2)) = some (0 : Fin 1) := by
    refine ((LM.act 1).toAss.mem_fibre (0 : Fin 2) (0 : Fin 1)).mp ?_
    decide
  have hm : (LM.act 1).toAss.toFinPointed.hom.toFun (some (1 : Fin 2)) = some (0 : Fin 1) := by
    refine ((LM.act 1).toAss.mem_fibre (1 : Fin 2) (0 : Fin 1)).mp ?_
    decide
  obtain ⟨c, -, hc⟩ := huniq 0
  exact absurd (Option.some_injective _ ((hc _ ha).trans (hc _ hm).symm)) (by decide)

/-- A functor `G : K → E` over `B`, regarded as a vertex of `Fun_B(K, E)`. -/
private def vertexOfHom {K B E : SSet.{u}} {f : K ⟶ B} {q : E ⟶ B}
    (G : K ⟶ E) (hG : G ≫ q = f) :
    (relativeFunctorSpace f q) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (curry (fst K Δ[0] ≫ G)) (𝟙 _)
    (by
      rw [Category.id_comp, ← yonedaEquiv_symm_zero (yonedaEquiv _),
        Equiv.symm_apply_apply, ← curry_natural_right, Category.assoc, hG]))

/-- Passing from `G` to its vertex and back returns `G`. -/
private lemma toHom_vertexOfHom {K B E : SSet.{u}} {f : K ⟶ B} {q : E ⟶ B}
    (G : K ⟶ E) (hG : G ≫ q = f) :
    relativeFunctorSpace.toHom (vertexOfHom G hG) = G := by
  rw [relativeFunctorSpace.toHom, homOfVertex, vertexOfHom]
  rw [← yonedaEquiv_comp, Equiv.symm_apply_apply, pullback.lift_fst]
  rw [uncurry_curry, lift_fst_assoc, Category.id_comp]

/-- The two components of a simplex of a pullback agree in the base. -/
private lemma pullback_cond_app {K L B : SSet.{u}} (f : K ⟶ B) (g : L ⟶ B)
    {d : SimplexCategoryᵒᵖ} (s : (pullback f g).obj d) :
    f.app _ ((pullback.fst f g).app _ s) = g.app _ ((pullback.snd f g).app _ s) := by
  have hd := NatTrans.congr_app (pullback.condition (f := f) (g := g)) d
  exact ConcreteCategory.congr_hom hd s

/-- Two simplices of a pullback with equal projections are equal. -/
private lemma pullback_ext' {K L B : SSet.{u}} {f : K ⟶ B} {g : L ⟶ B}
    {d : ℕ} {s t : (pullback f g) _⦋d⦌}
    (hfst : (pullback.fst f g).app _ s = (pullback.fst f g).app _ t)
    (hsnd : (pullback.snd f g).app _ s = (pullback.snd f g).app _ t) : s = t := by
  refine yonedaEquiv.symm.injective (pullback.hom_ext ?_ ?_)
  · rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, hfst]
  · rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, hsnd]

/-- A compatible pair of vertices, as a vertex of the pullback. -/
private def pullbackVertex {K L B : SSet.{u}} {f : K ⟶ B} {g : L ⟶ B}
    (a : K _⦋0⦌) (b : L _⦋0⦌) (hab : f.app _ a = g.app _ b) :
    (pullback f g) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (yonedaEquiv.symm a) (yonedaEquiv.symm b) (by
    rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, hab]))

/-- `pullbackVertex a b _` projects to `a`. -/
private lemma pullbackVertex_fst {K L B : SSet.{u}} {f : K ⟶ B} {g : L ⟶ B}
    (a : K _⦋0⦌) (b : L _⦋0⦌) (hab : f.app _ a = g.app _ b) :
    (pullback.fst f g).app _ (pullbackVertex a b hab) = a := by
  unfold pullbackVertex
  rw [← yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]

/-- `pullbackVertex a b _` projects to `b`. -/
private lemma pullbackVertex_snd {K L B : SSet.{u}} {f : K ⟶ B} {g : L ⟶ B}
    (a : K _⦋0⦌) (b : L _⦋0⦌) (hab : f.app _ a = g.app _ b) :
    (pullback.snd f g).app _ (pullbackVertex a b hab) = b := by
  unfold pullbackVertex
  rw [← yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]

/-- In `Δ¹ × K`, the edge `(0 → 1, v)` has target `(1, v)`. -/
private lemma δ_zero_prodIntervalEdge {K : SSet.{u}} (v : K _⦋0⦌) :
    (Δ[1] ⊗ K : SSet.{u}).δ 0 (prodIntervalEdge v) = (prodIntervalEnd K 1).app _ v := by
  refine Prod.ext ?_ (SSet.δ_comp_σ_self_apply (n := 0) (i := 0) v)
  refine stdSimplex.ext _ _ fun k => ?_
  fin_cases k
  rfl

/-- The component at a vertex of a transformation over `g` is an edge lying over `g`. -/
private lemma IsTransformationOver.app_edge {K : SSet.{u}} {p : O ⟶ lmNerve.{u}}
    {a b : LM} {g : a ⟶ b} {Q : O _⦋1⦌ → Prop} {T : Δ[1] ⊗ K ⟶ O}
    (hT : IsTransformationOver p g Q T) (v : K _⦋0⦌) :
    p.app _ (T.app _ (prodIntervalEdge v)) = lmEdge g := by
  have hover := congrArg (fun ψ => ψ.app _ (prodIntervalEdge v)) hT.1
  simp only [NatTrans.comp_app_apply] at hover
  refine hover.trans ?_
  change (yonedaEquiv.symm (lmEdge g)).app (op ⦋1⦌)
    (yonedaEquiv (𝟙 Δ[1])) = _
  rw [← yonedaEquiv_comp, Category.id_comp, yonedaEquiv.apply_symm_apply]

/-- The projection `N(Δᵒᵖ × [1]) → Δ¹` that sends `([n], i)` to its level `i`. -/
private def levelMap :
    deltaOpArrowNerve.{u} ⟶ Δ[1] where
  app _ := ↾fun c => SSet.stdSimplex.objMk ⟨fun i => (AsSmall.down.obj (c.obj i)).2,
    fun _ _ hle => leOfHom (AsSmall.down.map (c.map (homOfLE hle))).2⟩
  naturality _ _ _ := rfl

/-- `γ` takes the vertical edge `([d], 0) → ([d], 1)` to `θ = LCut.gammaApp d`. -/
private lemma lcutGammaFunctor_map_vertical (d : ℕ) :
    lcutGammaFunctor.map (X := (op ⦋d⦌, 0)) (Y := (op ⦋d⦌, 1))
        (𝟙 (op ⦋d⦌), homOfLE (by decide : (0 : Fin 2) ≤ 1)) =
      LCut.gammaApp d := by
  simp only [lcutGammaFunctor, CategoryTheory.Functor.map_id,
    Functor.uncurry_obj_map]
  rfl

/-- In `Δ[1]`, the identity edge `0 → 1` and the constant edge `0 → 0` start at the
same vertex. -/
private lemma stdSimplex_δ_one_comp_const_zero : SSet.stdSimplex.{u}.δ (1 : Fin 2) ≫
    𝟙 Δ[1] = SSet.stdSimplex.δ 1 ≫
      SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) := by
  rw [Category.comp_id]
  rw [CosimplicialObject.δ]
  erw [← Functor.map_comp]
  congr 1
  ext k : 3
  fin_cases k
  rfl

/-- The map `Λ[2, 0] → Δ[1]` that is `0 → 1` on the edge `01` and `0 → 0` on the
edge `02`. -/
private def hornTwoZeroOne :
    (Λ[2, 0] : SSet.{u}) ⟶ Δ[1] :=
  horn₂₀.isPushout.desc (𝟙 _) (SSet.stdSimplex.map
    (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)) stdSimplex_δ_one_comp_const_zero

/-- The horn `hornTwoZeroOne` does not extend to `Δ[2]`, since the extension would have
the vertices `0, 1, 0`, which do not increase. -/
private lemma not_exists_fill_hornTwoZeroOne : ¬ ∃ τ : Δ[2] ⟶ (Δ[1] : SSet.{u}),
    hornTwoZeroOne = Λ[2, 0].ι ≫ τ := by
  rintro ⟨τ, hτ⟩
  obtain ⟨a, rfl⟩ := SSet.stdSimplex.map_surjective τ
  have hl := horn₂₀.isPushout.inl_desc (𝟙 _) (SSet.stdSimplex.map
    (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)) stdSimplex_δ_one_comp_const_zero.{u}
  have hr := horn₂₀.isPushout.inr_desc (𝟙 _) (SSet.stdSimplex.map
    (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)) stdSimplex_δ_one_comp_const_zero.{u}
  rw [← hornTwoZeroOne, hτ, horn.ι_ι_assoc, CosimplicialObject.δ] at hl hr
  erw [← Functor.map_comp] at hl hr
  rw [← SSet.stdSimplex.map_id] at hl
  have v₁ := congrArg (fun b ↦ b.toOrderHom 1) (SSet.stdSimplex.map_injective hl)
  have v₂ := congrArg (fun b ↦ b.toOrderHom 1) (SSet.stdSimplex.map_injective hr)
  simp only [OrderHom.comp_coe, Function.comp_apply,
    SimplexCategory.comp_toOrderHom, SimplexCategory.const_apply] at v₁ v₂
  rw [show (SimplexCategory.δ (2 : Fin 3)).toOrderHom 1 = 1 from rfl] at v₁
  rw [show (SimplexCategory.δ (1 : Fin 3)).toOrderHom 1 = 2 from rfl] at v₂
  have hle := a.toOrderHom.monotone (show (1 : Fin 3) ≤ 2 by decide)
  rw [v₁, v₂] at hle
  exact absurd hle (by decide)

/-- Whatever `r : K ⟶ B` is, the edge `(a, 0 → 1)` of `K × Δ¹` fails to be coCartesian
for the first projection followed by `r`: a horn whose `Δ¹`-edges are `0 → 1` and `0 → 0`
cannot be filled. -/
private lemma not_isCocartesianEdge_fst_comp {K B : SSet.{u}} (r : K ⟶ B)
    (a : K _⦋1⦌) : ¬ IsCocartesianEdge (fst K Δ[1] ≫ r)
      ((a, yonedaEquiv (𝟙 Δ[1])) : (K ⊗ Δ[1] : SSet.{u}) _⦋1⦌) := by
  intro hcoc
  let t : Δ[2] ⟶ K := SSet.stdSimplex.map (SimplexCategory.σ 1) ≫ yonedaEquiv.symm a
  have sq : CommSq (lift (Λ[2, 0].ι ≫ t) hornTwoZeroOne) Λ[2, 0].ι
      (fst K Δ[1] ≫ r) (t ≫ r) := by
    refine ⟨?_⟩
    rw [lift_fst_assoc, Category.assoc]
  have h01 : horn.edge.{u} 2 0 0 1 (Fin.zero_le _) (by decide) = yonedaEquiv horn₂₀.ι₀₁ := by
    refine Subtype.ext (SSet.stdSimplex.ext _ _ ?_)
    decide
  have hfirst : (lift (Λ[2, 0].ι ≫ t) hornTwoZeroOne).app _
      (horn.edge.{u} 2 0 0 1 (Fin.zero_le _) (by decide)) =
        (a, yonedaEquiv (𝟙 Δ[1])) := by
    rw [h01, ← yonedaEquiv_comp, comp_lift]
    refine Prod.ext ?_ ?_
    · refine (congrArg yonedaEquiv
        (lift_fst (horn₂₀.ι₀₁ ≫ Λ[2, 0].ι ≫ t) (horn₂₀.ι₀₁ ≫ hornTwoZeroOne))).trans ?_
      rw [← Category.assoc, ← Category.assoc]
      rw [yonedaEquiv_comp, show yonedaEquiv ((horn₂₀.ι₀₁ ≫ Λ[2, 0].ι) ≫
            SSet.stdSimplex.map (SimplexCategory.σ 1)) =
          yonedaEquiv (𝟙 Δ[1]) from SSet.stdSimplex.ext _ _ fun k => by fin_cases k <;> rfl,
        yonedaEquiv_symm_app_id]
    · refine (congrArg yonedaEquiv
        (lift_snd (horn₂₀.ι₀₁ ≫ Λ[2, 0].ι ≫ t) (horn₂₀.ι₀₁ ≫ hornTwoZeroOne))).trans ?_
      rw [hornTwoZeroOne]
      rw [horn₂₀.isPushout.inl_desc]
  obtain ⟨⟨d, hd, -⟩⟩ := hcoc 0 _ _ hfirst sq
  refine not_exists_fill_hornTwoZeroOne ⟨d ≫ snd _ _, ?_⟩
  rw [← Category.assoc, hd, lift_snd]

/-- Condition (3): vertical edges `([d], 0) → ([d], 1)`, which lie over `θ`, count as inert.
This rules out an inert class from which they are missing. Catalogue: ht-def-a-module. -/
theorem isLCutInertEdge_vertical (d : ℕ) :
    IsLCutInertEdge (dEdge.{u} (𝟙 ⦋d⦌) (by decide : (0 : Fin 2) ≤ 1)) := by
  refine (isLCutInertEdge_dEdge _ _).2 ⟨⟨0, by simp only [zero_add, Std.le_refl],
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => Fin.ext rfl))⟩, ?_⟩
  intro _ hj
  exact absurd hj (by decide)

/-- Condition (2) excludes `δ¹ : [0] → [1]`, `0 ↦ 0`, at level `0`: the map is inert, yet the top
vertex is not in its image. This rules out a definition that forgets `α(m) = n`.
Catalogue: ht-def-a-module. -/
theorem not_isLCutInertEdge_δ_one_bottom : ¬ IsLCutInertEdge
    (dEdge.{u} (SimplexCategory.δ (n := 0) 1) (le_refl (0 : Fin 2))) := by
  rw [isLCutInertEdge_dEdge]
  intro hin
  exact absurd (hin.2 rfl rfl) (by decide)

/-- Condition (1) accepts that same `δ¹ : [0] → [1]` at level `1`, because `Alg_{A∞}` requires
nothing beyond inertness of `α`. This rules out a definition that demands `α(m) = n` at level `1`
as well. Catalogue: ht-def-a-module. -/
theorem isLCutInertEdge_δ_one_top : IsLCutInertEdge
    (dEdge.{u} (SimplexCategory.δ (n := 0) 1) (le_refl (1 : Fin 2))) := by
  refine (isLCutInertEdge_dEdge _ _).2 ⟨⟨0, by simp only [add_zero, zero_add, zero_le],
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => by
      obtain rfl : k = 0 :=
        Fin.ext (Nat.lt_one_iff.1 (lt_of_lt_of_le k.2 (by simp only [zero_add, Std.le_refl])))
      rfl))⟩, ?_⟩
  intro hi _
  exact absurd hi (by decide)

/-- Non-instance: at neither level is the degeneracy `σ⁰ : [1] → [0]` inert. This rules out an
inert class consisting of all edges. Catalogue: ht-def-a-module. -/
theorem not_isLCutInertEdge_σ (l : Fin 2) : ¬ IsLCutInertEdge
    (dEdge.{u} (SimplexCategory.σ (n := 0) 0) (le_refl l)) := by
  rw [isLCutInertEdge_dEdge]
  intro hin
  obtain ⟨⟨k, hk, -⟩, -⟩ := hin
  simp only [zero_add, nonpos_iff_eq_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false] at hk

/-- The A∞-modules are precisely the functors over γ that send every inert edge to an inert edge
of `O^⊗`. This rules out a wrong target class, such as active edges or no condition at all.
Catalogue: ht-def-a-module. -/
theorem mem_aInfinityModules_iff (p : O ⟶ lmNerve.{u})
    (F : (relativeFunctorSpace lcutGammaNerve.{u} p) _⦋0⦌) :
    F ∈ (aInfinityModules p).obj (op ⦋0⦌) ↔
      ∀ a, IsLCutInertEdge a →
        IsInertOver (p ≫ lmProj) ((relativeFunctorSpace.toHom F).app _ a) := by
  refine ⟨fun hmem => ?_, fun hinert => ?_⟩
  · exact of_mem_largestWith hmem
  · exact mem_largestWith_zero hinert

/-- Restriction to `N(Δ)ᵒᵖ × {1}` is what forgets the module structure: the underlying algebra of a
module `f` is `f|{1}`. This rules out a restriction to `N(Δ)ᵒᵖ × {0}`, which would give back the
object underlying the module.
Catalogue: ht-def-a-module. -/
theorem homOfVertex_aInfinityModuleForget (p : O ⟶ lmNerve.{u})
    (F : (aInfinityModules p : SSet.{u}) _⦋0⦌) :
    homOfVertex ((aInfinityModuleForget p).app _ F) =
      deltaOpArrowEnd 1 ≫ relativeFunctorSpace.toHom F.1 := by
  -- under the tensor-hom adjunction, restricting to the end is whiskering with its inclusion
  have hrestr : ∀ {L : SSet.{u}} (ψ : L ⟶ (ihom deltaOpArrowNerve.{u}).obj O),
      uncurry (ψ ≫ (pre (deltaOpArrowEnd.{u} 1)).app O) =
        deltaOpArrowEnd.{u} 1 ▷ L ≫ uncurry ψ := by
    intro L ψ
    rw [uncurry_natural_left, uncurry_pre]
    rw [← Category.assoc, whisker_exchange]
    rw [Category.assoc, ← uncurry_eq]
  rw [relativeFunctorSpace.toHom, homOfVertex, homOfVertex]
  rw [← Category.assoc, comp_lift, Category.comp_id]
  change lift (𝟙 _) _ ≫ uncurry
    (yonedaEquiv.symm (((pre (deltaOpArrowEnd 1)).app O).app _
      ((pullback.fst _ _ :
        relativeFunctorSpace lcutGammaNerve.{u} p ⟶ _).app _ F.1))) = _
  rw [← yonedaEquiv_symm_comp, hrestr]
  rw [← Category.assoc, lift_whiskerRight, Category.id_comp]
  congr 2

/-- Degenerate case: for the identity `p = 𝟙`, `N(Δ)ᵒᵖ × Δ¹` is weakly enriched over itself, and
this is the terminal such enrichment. This rules out any condition that identities violate:
Cartesian edges in place of coCartesian ones, lifts attached at the wrong end, or a product cone
with its legs reversed.
Catalogue: ht-def-weakly-enriched-over-a-planar-operad-left-tensored-over-an-a. -/
theorem isLCutFibrous_id :
    IsLCutFibrous (𝟙 deltaOpArrowNerve.{u}) := by
  refine ⟨MorphismProperty.id_mem _ _, ?_, ?_, ?_⟩
  · exact fun _ a _ ha => ⟨a, ha, rfl, isCocartesianEdge_id' a⟩
  · intro d x a b _ _ l w t r₀ r _ _ _ hr₀ hr hlast
    refine ⟨r₀, hr₀.trans (Category.comp_id _), Category.comp_id _, fun i => ?_⟩
    exact ⟨r i, (hr i).trans (Category.comp_id _), Category.comp_id _, hlast i⟩
  · exact fun d x a s hx hs =>
      ⟨x, a, rfl, fun i => ⟨(hx.2 i).1, (hs i).symm, rfl, isCocartesianEdge_id' _⟩⟩

/-- The vertex `([0], 1)` goes to `⟨0⟩`, because `Cut([0]) = ⟨0⟩`. -/
private lemma lcutGamma_vertex_zero_one : (lcutGammaNerve.{u} ≫ lmProj).app (op ⦋0⦌)
    (ComposableArrows.mk₀ (AsSmall.up.obj (op ⦋0⦌, (1 : Fin 2)))) = finStarVertex 0 :=
  ULift.ext _ _ <| ComposableArrows.ext₀ rfl

/-- Non-instance: a simplicial set without vertices is never weakly enriched, because condition (4)
over `([0], 1)` asks for an object realising the empty product. This rules out a definition that
omits condition (4).
Catalogue: ht-def-weakly-enriched-over-a-planar-operad-left-tensored-over-an-a. -/
theorem not_isLCutFibrous_of_isEmpty {E : SSet.{u}} (r : E ⟶ deltaOpArrowNerve.{u})
    [IsEmpty (E _⦋0⦌)] : ¬ IsLCutFibrous r := by
  intro hfib
  obtain ⟨y, -⟩ := hfib.2.2.2 0 _ Fin.elim0 Fin.elim0
    ⟨lcutGamma_vertex_zero_one, fun i => i.elim0⟩ fun i => i.elim0
  exact isEmptyElim y

/-- Degenerate case: `N(Δ)ᵒᵖ × Δ¹` is left-tensored over itself through `p = 𝟙`, since all edges
are coCartesian for the identity. This rules out a left-tensored clause that identities violate,
such as one with Cartesian edges or with lifts attached at the wrong end.
Catalogue: ht-def-weakly-enriched-over-a-planar-operad-left-tensored-over-an-a. -/
theorem isLCutLeftTensored_id :
    IsLCutLeftTensored (𝟙 deltaOpArrowNerve.{u}) := by
  refine ⟨isLCutFibrous_id, MorphismProperty.id_mem _ _, ?_⟩
  exact fun _ a ha => ⟨a, ha, rfl, isCocartesianEdge_id' a⟩

/-- The A∞-modules of `p` are exactly the sections under which every inert edge becomes a
`p`-coCartesian edge with inert image. This rules out a definition that forgets to ask for
coCartesian edges.
Catalogue: ht-def-weakly-enriched-over-a-planar-operad-left-tensored-over-an-a. -/
theorem mem_lcutAInfinityModules_iff {E : SSet.{u}} (r : E ⟶ deltaOpArrowNerve.{u})
    (F : (relativeFunctorSpace (𝟙 deltaOpArrowNerve.{u}) r) _⦋0⦌) :
    F ∈ (lcutAInfinityModules r).obj (op ⦋0⦌) ↔
      ∀ a, IsLCutInertEdge a →
        IsLCutInertEdge (r.app _ ((relativeFunctorSpace.toHom F).app _ a)) ∧
          IsCocartesianEdge r ((relativeFunctorSpace.toHom F).app _ a) :=
  ⟨fun hF => of_mem_largestWith hF, fun ha => mem_largestWith_zero ha⟩

/-- The identity section is an A∞-module for `p = 𝟙`: it fixes every inert edge, and all edges are
`𝟙`-coCartesian. This rules out a condition too strong for the terminal case, for instance a target
class of non-inert edges or Cartesian edges in place of coCartesian ones.
Catalogue: ht-def-weakly-enriched-over-a-planar-operad-left-tensored-over-an-a. -/
theorem id_mem_lcutAInfinityModules : vertexOfHom (𝟙 deltaOpArrowNerve.{u})
    (Category.id_comp _) ∈
      (lcutAInfinityModules (𝟙 deltaOpArrowNerve.{u})).obj (op ⦋0⦌) := by
  refine (mem_lcutAInfinityModules_iff _ _).2 fun a ha => ?_
  rw [toHom_vertexOfHom]
  exact ⟨ha, isCocartesianEdge_id' _⟩

/-- Non-instance: let `p = fst : N(Δᵒᵖ × [1]) × Δ¹ → N(Δᵒᵖ × [1])`, with the section
`x ↦ (x, level x)`. This is no A∞-module: the vertical edge `([0], 0) → ([0], 1)` is inert, but its
image `(·, 0 → 1)` is not `p`-coCartesian. This rules out a definition that only asks `p(e)` to be
inert and forgets coCartesianness.
Catalogue: ht-def-weakly-enriched-over-a-planar-operad-left-tensored-over-an-a. -/
theorem level_not_mem_lcutAInfinityModules : vertexOfHom (lift (𝟙 _) levelMap.{u})
    (lift_fst _ _) ∉
      (lcutAInfinityModules (fst deltaOpArrowNerve.{u} Δ[1])).obj (op ⦋0⦌) := by
  intro hsec
  have hval : (lift (𝟙 _) levelMap.{u}).app _
        (dEdge.{u} (𝟙 ⦋0⦌) (by decide : (0 : Fin 2) ≤ 1)) =
      (dEdge.{u} (𝟙 ⦋0⦌) (by decide : (0 : Fin 2) ≤ 1),
        yonedaEquiv (𝟙 Δ[1])) :=
    Prod.ext rfl (stdSimplex.ext _ _ fun k => by fin_cases k <;> rfl)
  have hco := ((mem_lcutAInfinityModules_iff _ _).1 hsec _ (isLCutInertEdge_vertical.{u} 0)).2
  rw [toHom_vertexOfHom] at hco
  rw [hval, ← Category.comp_id (fst deltaOpArrowNerve.{u} Δ[1])] at hco
  exact not_isCocartesianEdge_fst_comp _ _ hco

/-- For a module `f` of `p`, the underlying algebra is `f|{1}`, so the module structure is forgotten
by restricting to `N(Δ)ᵒᵖ × {1}`. This rules out a restriction to `N(Δ)ᵒᵖ × {0}`, which would give
back the object underlying the module.
Catalogue: ht-def-weakly-enriched-over-a-planar-operad-left-tensored-over-an-a. -/
theorem homOfVertex_lcutAInfinityModuleForget {E : SSet.{u}} (r : E ⟶ deltaOpArrowNerve.{u})
    (F : (lcutAInfinityModules r : SSet.{u}) _⦋0⦌) :
    homOfVertex ((lcutAInfinityModuleForget r).app _ F) =
      deltaOpArrowEnd 1 ≫ relativeFunctorSpace.toHom F.1 := by
  -- under the tensor-hom adjunction, restricting to the end is whiskering with its inclusion
  have hrestr : ∀ {L : SSet.{u}} (ψ : L ⟶ (ihom deltaOpArrowNerve.{u}).obj E),
      uncurry (ψ ≫ (pre (deltaOpArrowEnd.{u} 1)).app E) =
        deltaOpArrowEnd.{u} 1 ▷ L ≫ uncurry ψ := by
    intro L ψ
    rw [uncurry_natural_left, uncurry_pre]
    rw [← Category.assoc, whisker_exchange]
    rw [Category.assoc, ← uncurry_eq]
  rw [relativeFunctorSpace.toHom, homOfVertex, homOfVertex]
  rw [← Category.assoc, comp_lift, Category.comp_id]
  change lift (𝟙 _) _ ≫ uncurry
    (yonedaEquiv.symm (((pre (deltaOpArrowEnd 1)).app E).app _
      ((pullback.fst _ _ :
        relativeFunctorSpace (𝟙 deltaOpArrowNerve.{u}) r ⟶ _).app _ F.1))) = _
  rw [← yonedaEquiv_symm_comp, hrestr]
  rw [← Category.assoc, lift_whiskerRight, Category.id_comp]
  congr 2

/-- The planar ∞-operad `M ×_{Δ¹} {1}` consists of the part of `M` at the end `1`, with its
projection to `N(Δ)ᵒᵖ`: a vertex `s` of it lies over `(lcutPlanarOperad s, 1)`. This rules out a
pullback taken at the module end `0`, or a different projection.
Catalogue: ht-def-weakly-enriched-over-a-planar-operad-left-tensored-over-an-a. -/
theorem lcutPlanarOperad_over {E : SSet.{u}} (r : E ⟶ deltaOpArrowNerve.{u})
    (s : (pullback r (deltaOpArrowEnd 1)) _⦋0⦌) :
    r.app _ ((pullback.fst r (deltaOpArrowEnd 1)).app _ s) =
      ComposableArrows.mk₀ (AsSmall.up.obj
        (AsSmall.down.obj (((lcutPlanarOperad r).app _ s).obj 0), (1 : Fin 2))) := by
  refine (pullback_cond_app r (deltaOpArrowEnd 1) s).trans ?_
  exact ComposableArrows.ext₀ rfl

/-- The weakly enriched ∞-category `M_{([0], 0)}` has, for `p = 𝟙`, only the vertex `([0], 0)`.
This rules out a fibre taken at the algebra end `([0], 1)`, or over some other `[n]`.
Catalogue: ht-def-weakly-enriched-over-a-planar-operad-left-tensored-over-an-a. -/
theorem lcutModuleFiber_id_vertex
    (s : (lcutModuleFiber (𝟙 deltaOpArrowNerve.{u})) _⦋0⦌) :
    (pullback.fst _ _ :
      lcutModuleFiber (𝟙 deltaOpArrowNerve.{u}) ⟶ _).app _ s =
        ComposableArrows.mk₀
          (AsSmall.up.obj (op ⦋0⦌, (0 : Fin 2))) :=
  pullback_cond_app _ _ s

/-- Coordinates are swapped by `Δ¹ × N(Δ)ᵒᵖ → N(Δᵒᵖ × [1])`, `(i, [d]) ↦ ([d], i)`. A vertex of
`M^♮` over `[d]` is therefore an edge from something over `LCut([d])` (at `i = 0`) to something over
`Cut([d])` (at `i = 1`). This rules out a flipped `Δ¹` coordinate.
Catalogue: ht-con-the-simplicial-set-m-over-n-op-and-its-inert-sub-simplicial. -/
theorem intervalTimesDeltaOp_vertex (i : Fin 2) (d : ℕ) :
    intervalTimesDeltaOp.{u}.app _ (stdSimplex.obj₀Equiv.symm i,
      ComposableArrows.mk₀ (AsSmall.up.obj (op ⦋d⦌))) =
      ComposableArrows.mk₀ (AsSmall.up.obj (op ⦋d⦌, i)) :=
  ComposableArrows.ext₀ rfl

/-- A vertex of `M^♮` belongs to `M^♮_1` exactly if it is inert as an edge of `O^⊗`. This rules out
a different class of edges, such as the active ones or all of them.
Catalogue: ht-con-the-simplicial-set-m-over-n-op-and-its-inert-sub-simplicial. -/
theorem mem_lmNaturalInert_iff (p : O ⟶ lmNerve.{u}) (s : (lmNatural p) _⦋0⦌) :
    s ∈ (lmNaturalInert p).obj (op ⦋0⦌) ↔
      IsInertOver (p ≫ lmProj)
        (edgeOfArrowVertex ((pullback.fst _ _ : lmNatural p ⟶ _).app _ s)) := by
  refine ⟨fun hs => ?_, fun hs b => ?_⟩
  · simpa only [op_id, Functor.map_id_apply] using hs (𝟙 _)
  · rw [Subsingleton.elim b (𝟙 _)]
    simpa only [op_id, Functor.map_id_apply] using hs

/-- What the vertices are: one of `M^♮` over `[d]` is the same as an edge of `O^⊗` over
`θ = γ([d], 0 → 1) : (⟨d+1⟩, {d+1}) → (⟨d⟩, ∅)`. This rules out `M^♮` formed with some other edge of
`γ`, whether by reversing `Δ¹` or by evaluating `γ` at a single end.
Catalogue: ht-con-the-simplicial-set-m-over-n-op-and-its-inert-sub-simplicial. -/
theorem lmNatural_vertex (p : O ⟶ lmNerve.{u}) (d : ℕ) (s : (lmNatural p) _⦋0⦌)
    (hs : (lmNaturalProj p).app _ s = ComposableArrows.mk₀ (AsSmall.up.obj (op ⦋d⦌))) :
    p.app _ (edgeOfArrowVertex ((pullback.fst _ _ : lmNatural p ⟶ _).app _ s)) =
      lmEdge (LCut.gammaApp d) := by
  -- the curried `γ` may be applied to the vertex `[d]` or composed with the map naming it
  have hpoint : yonedaEquiv.symm ((curry (intervalTimesDeltaOp ≫ lcutGammaNerve.{u})).app _
      (ComposableArrows.mk₀ (AsSmall.up.obj (op ⦋d⦌)))) =
      yonedaEquiv.symm (ComposableArrows.mk₀ (AsSmall.up.obj (op ⦋d⦌))) ≫
        curry (intervalTimesDeltaOp ≫ lcutGammaNerve.{u}) :=
    (yonedaEquiv_symm_comp _ _).symm
  have hbase := pullback_cond_app ((ihom Δ[1]).map p)
    (curry (intervalTimesDeltaOp ≫ lcutGammaNerve.{u})) s
  change _ =
    (curry (intervalTimesDeltaOp ≫ lcutGammaNerve.{u})).app _
      ((lmNaturalProj p).app _ s) at hbase
  rw [hs] at hbase
  rw [edgeOfArrowVertex, ← yonedaEquiv_comp, Category.assoc]
  rw [← uncurry_natural_right, yonedaEquiv_symm_comp, hbase]
  rw [hpoint, uncurry_natural_left, uncurry_curry, yonedaEquiv_comp]
  refine ULift.ext _ _ <| ComposableArrows.ext₁ rfl rfl ?_
  refine (lcutGammaFunctor_map_vertical d).trans ?_
  refine ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- `(i, ∗) ↦ (γ([d], i), i)` as a map `Δ¹ × Δ⁰ → LM^⊗ × Δ¹`. -/
private def lmNaturalLevelMap (d : ℕ) :
    (Δ[1] ⊗ Δ[0] : SSet.{u}) ⟶ lmNerve.{u} ⊗ Δ[1] :=
  lift
    (Δ[1] ◁ yonedaEquiv.symm (ComposableArrows.mk₀ (AsSmall.up.obj (op ⦋d⦌))) ≫
      intervalTimesDeltaOp ≫ lcutGammaNerve)
    (fst _ _)

/-- The vertex of `M^♮` over `[d]` given by the edge `(θ, 0 → 1)`, where `M^♮` is formed for
`fst : LM^⊗ × Δ¹ → LM^⊗`. -/
private def lmNaturalLevelVertex (d : ℕ) :
    (lmNatural (fst lmNerve.{u} Δ[1])) _⦋0⦌ :=
  pullbackVertex (yonedaEquiv (curry (lmNaturalLevelMap d)))
    (ComposableArrows.mk₀ (AsSmall.up.obj (op ⦋d⦌))) (by
      apply yonedaEquiv.symm.injective
      rw [← yonedaEquiv_symm_comp, Equiv.symm_apply_apply]
      rw [← curry_natural_right, lmNaturalLevelMap, lift_fst]
      refine (curry_natural_left _ _).trans (yonedaEquiv_symm_comp _ _))

/-- Non-instance: for `fst : LM^⊗ × Δ¹ → LM^⊗`, the edge `(θ, 0 → 1)` defines a vertex of `M^♮` over
`[d]` that is not in `M^♮_1`, since the edge is not coCartesian and so not inert. This rules out an
`M^♮_1` equal to the whole of `M^♮`, or one testing only that the image in `N(Fin∗)` is inert.
Catalogue: ht-con-the-simplicial-set-m-over-n-op-and-its-inert-sub-simplicial. -/
theorem lmNaturalLevelVertex_not_mem_lmNaturalInert (d : ℕ) :
    lmNaturalLevelVertex.{u} d ∉
      (lmNaturalInert (fst lmNerve.{u} Δ[1])).obj (op ⦋0⦌) := by
  rw [mem_lmNaturalInert_iff]
  intro hinert
  have hco := hinert.2
  have hsnd : (snd lmNerve.{u} Δ[1]).app _ (edgeOfArrowVertex ((pullback.fst _ _ :
      lmNatural (fst lmNerve.{u} Δ[1]) ⟶ _).app _ (lmNaturalLevelVertex d))) =
      yonedaEquiv (𝟙 Δ[1]) := by
    rw [edgeOfArrowVertex, ← yonedaEquiv_comp]
    rw [lmNaturalLevelVertex]
    erw [pullbackVertex_fst]
    rw [Equiv.symm_apply_apply, uncurry_curry, Category.assoc]
    rw [lmNaturalLevelMap, lift_snd, lift_fst]
  generalize edgeOfArrowVertex ((pullback.fst _ _ :
    lmNatural (fst lmNerve.{u} Δ[1]) ⟶ _).app _ (lmNaturalLevelVertex d)) = a at hco hsnd
  obtain ⟨s, t⟩ := a
  obtain rfl : t = yonedaEquiv (𝟙 Δ[1]) := hsnd
  exact not_isCocartesianEdge_fst_comp lmProj _ hco

/-- Some `q`-coCartesian edge over `(a, m) → m` ends at the object `C ⊗ N`, and it is not inert.
This rules out a `C ⊗ •` defined through an inert edge (which would project to `N`) or through an
edge that is not coCartesian.
Catalogue: ht-def-operadic-colimit-diagram-4. -/
theorem LeftTensorFunctor.exists_edge {p : O ⟶ lmNerve.{u}} {x : (lmAlgebraFiber p) _⦋0⦌}
    (S : LeftTensorFunctor p x) (y : (lmModuleFiber p) _⦋0⦌) :
    ∃ a : O _⦋1⦌, p.app _ a = lmEdge (LM.act 1) ∧ ¬ IsInertOver (p ≫ lmProj) a ∧
      IsCocartesianEdge p a ∧
        O.δ 0 a = (pullback.fst _ _ : lmModuleFiber p ⟶ O).app _ (S.tensor.app _ y) := by
  obtain ⟨T, -, -, hT, -, -, -, -, htarget, -, -⟩ := S.isTensor
  have hover := hT.app_edge y
  refine ⟨T.app _ (prodIntervalEdge y), hover, ?_, hT.2 y, ?_⟩
  · intro hinert
    have himg := hinert.1
    change FinPointed.inert (lmProj.app _ (p.app _ _)).down.hom at himg
    rw [hover] at himg
    exact not_inert_act.{u} himg
  · rw [← δ_naturality_apply, δ_zero_prodIntervalEdge]
    rw [← NatTrans.comp_app_apply, htarget]
    rfl

/-- If tensoring with some object `C` of `C_a` is strictly the identity, as for a strict unit, then
the tensor condition at `C` already makes an operadic colimit diagram a colimit diagram. This rules
out a tensor condition that skips some of the `C`, and a `MapsToColimit` that tests a cocone other
than the image of the given one.
Catalogue: ht-def-operadic-colimit-diagram-4. -/
theorem IsOperadicColimit.isColimitCocone {q : O ⟶ lmNerve.{u}} {K : SSet.{u}}
    {p₀ : K ⟶ lmModuleFiber q} {c : (coconeSpace p₀) _⦋0⦌} (h : IsOperadicColimit q c)
    (a : (lmAlgebraFiber q) _⦋0⦌) (T : LeftTensorFunctor q a) (hT : T.tensor = 𝟙 _) :
    IsColimitCocone c := by
  have image : MapsToColimit T.tensor c := h.2 a T
  rw [hT] at image
  obtain ⟨d, hpt, hcone, hcolim⟩ := image
  -- the image cocone `d` lives over `p₀ ≫ 𝟙`, which has to be replaced by `p₀` first
  have base : p₀ ≫ 𝟙 _ = p₀ := Category.comp_id _
  revert d
  rw [base]
  intro d hpt hcone hcolim
  have same : d = c := by
    refine pullback_ext' ?_ ?_
    · rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id] at hcone
      exact hcone
    · exact hpt
  subst same
  exact hcolim

/-- Degenerate case: with no objects of `C_a` there is nothing to tensor with, and an operadic
colimit diagram is a colimit diagram. Catches the clause on `c` itself left out, when every cocone
would qualify, and a definition that demands some tensor functor to exist, when none would.
Catalogue: ht-def-operadic-colimit-diagram-4. -/
theorem isOperadicColimit_iff_of_isEmpty {q : O ⟶ lmNerve.{u}}
    [IsEmpty ((lmAlgebraFiber q) _⦋0⦌)] {K : SSet.{u}} {p₀ : K ⟶ lmModuleFiber q}
    (c : (coconeSpace p₀) _⦋0⦌) : IsOperadicColimit q c ↔ IsColimitCocone c :=
  and_iff_left fun a => isEmptyElim a

/-- Degenerate case: with no objects of `C_a` there is nothing to tensor with, and an operadic
colimit diagram is a colimit diagram. Catches the clause on `c` itself left out: every cocone would
qualify, an object that is not initial among them for the empty diagram.
Catalogue: ht-def-operadic-colimit-diagram-4. -/
theorem isOperadicColimit_iff_isColimitCocone_of_isEmpty {q : O ⟶ lmNerve.{u}}
    [IsEmpty ((lmAlgebraFiber q) _⦋0⦌)] {K : SSet.{u}} {p₀ : K ⟶ lmModuleFiber q}
    (c : (coconeSpace p₀) _⦋0⦌) : IsOperadicColimit q c ↔ IsColimitCocone c :=
  isOperadicColimit_iff_of_isEmpty c

/-- In the source's setting the unit acts as the identity. Whenever some `C ⊗ •` is the identity, an
operadic colimit diagram is exactly what the source asks for: a cocone that every `C ⊗ •` takes to a
colimit diagram. Catches ⸢some `C`⸣ for ⸢every⸣, and `MapsToColimit` read off another cocone.
Catalogue: ht-def-operadic-colimit-diagram-4. -/
theorem isOperadicColimit_iff_of_tensor_eq_id {q : O ⟶ lmNerve.{u}} {K : SSet.{u}}
    {p₀ : K ⟶ lmModuleFiber q} {c : (coconeSpace p₀) _⦋0⦌} (a : (lmAlgebraFiber q) _⦋0⦌)
    (T : LeftTensorFunctor q a) (hT : T.tensor = 𝟙 _) :
    IsOperadicColimit q c ↔
      ∀ (b : (lmAlgebraFiber q) _⦋0⦌) (S : LeftTensorFunctor q b), MapsToColimit S.tensor c := by
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have image : MapsToColimit T.tensor c := h a T
  rw [hT] at image
  obtain ⟨d, hpt, hcone, hcolim⟩ := image
  -- as above, replace the base `p₀ ≫ 𝟙` of the image cocone by `p₀`
  have base : p₀ ≫ 𝟙 _ = p₀ := Category.comp_id _
  revert d
  rw [base]
  intro d hpt hcone hcolim
  have same : d = c := by
    refine pullback_ext' ?_ ?_
    · rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id] at hcone
      exact hcone
    · exact hpt
  subst same
  exact hcolim

/-- A morphism `m : s ⟶ t`, seen as an edge of `LM^⊗`, ends at the vertex `t`. -/
private lemma lmNerve_δ_zero_lmEdge {s t : LM} (m : s ⟶ t) :
    lmNerve.{u}.δ 0 (lmEdge m) = lmVertex t := by
  refine ULift.ext _ _ ?_
  exact ComposableArrows.ext₀ rfl

/-- When `λ` exhibits `M` as free, there is a coCartesian edge with target `M`, namely the
multimorphism `(A, M₀) → M`; that is, `A ⊗ M₀ ≃ M`. Catches a definition that forgets the
coCartesian (equivalence) requirement.
Catalogue: ht-def-free-module-2. -/
theorem ExhibitsFreeModule.exists_cocartesian {r : O ⟶ lmNerve.{u}}
    {R : (assocAlgebras (lmAlgebraProj r) : SSet.{u}) _⦋0⦌}
    {M : (leftModuleObjectsOver r R) _⦋0⦌} {l : O _⦋1⦌}
    (hfree : ExhibitsFreeModule r M l) :
    ∃ e : O _⦋1⦌, IsCocartesianEdge r e ∧
      O.δ 0 e = (leftModuleSection r M).app _ (lmVertex (LM.ofColor .m)) := by
  obtain ⟨-, -, _, _, _, _, T, -, -, -, -, -, -, -, -, -, -, hT, hcart⟩ := hfree
  have corner : O.δ 0 (O.δ 1 T) = O.δ 0 (O.δ 0 T) :=
    SSet.δ_comp_δ_apply (n := 0) (i := 0) (j := 0) (le_refl _) T
  refine ⟨O.δ 1 T, hcart, ?_⟩
  rw [corner, hT, ← lmNerve_δ_zero_lmEdge (LM.act 1)]
  exact (NatTrans.naturality_apply (leftModuleSection r M) _ _).symm

/-- Non-instance: take the projection `fst : LM^⊗ × Δ¹ → LM^⊗`. An edge `λ` whose component in `Δ¹`
is `0 → 1` never exhibits a module as free.
Catalogue: ht-def-free-module-2. -/
theorem not_exhibitsFreeModule_fst
    {R : (assocAlgebras (lmAlgebraProj (fst lmNerve.{u} Δ[1])) : SSet.{u}) _⦋0⦌}
    (M : (leftModuleObjectsOver (fst lmNerve.{u} Δ[1]) R) _⦋0⦌)
    (l : (lmNerve.{u} ⊗ Δ[1] : SSet.{u}) _⦋1⦌)
    (hl : l.2 = yonedaEquiv (𝟙 Δ[1])) :
    ¬ ExhibitsFreeModule (fst lmNerve.{u} Δ[1]) M l := by
  rintro ⟨-, hend, k, _, m, r, T, -, -, -, -, hm, -, -, hr0, hr1, hT2, hT0, hcart⟩
  -- the last vertex of `T` has level `1`
  have l_one : l.2 1 = 1 := by rw [hl]; rfl
  have target : (lmNerve.{u} ⊗ Δ[1] : SSet.{u}).δ 0
      ((leftModuleSection _ M).app _ (lmEdge (LM.act 1))) =
      (leftModuleSection _ M).app _ (lmVertex (LM.ofColor .m)) := by
    rw [(lmNerve_δ_zero_lmEdge.{u} (LM.act 1)).symm]
    exact (NatTrans.naturality_apply (leftModuleSection _ M) _ _).symm
  have T_two : T.2 2 = 1 := by
    have k₁ : T.2 2 = ((leftModuleSection _ M).app _ (lmEdge (LM.act 1))).2 1 :=
      congrArg (fun x => x.2 1) hT0
    have k₂ : ((leftModuleSection _ M).app _ (lmEdge (LM.act 1))).2 1 =
        ((leftModuleSection _ M).app _ (lmVertex (LM.ofColor .m))).2 0 :=
      congrArg (fun x => x.2 0) target
    have k₃ : l.2 1 = ((leftModuleSection _ M).app _ (lmVertex (LM.ofColor .m))).2 0 :=
      congrArg (fun x => x.2 0) hend
    exact (k₁.trans k₂).trans (k₃.symm.trans l_one)
  -- the first vertex of `T` has level `0`
  have l_zero : l.2 0 = 0 := by rw [hl]; rfl
  have r_one : r.2 1 = 0 := (congrArg (fun x => x.2 0) hr0).trans l_zero
  have r_zero : r.2 0 = 0 :=
    le_antisymm ((stdSimplex.monotone_apply r.2 (Fin.zero_le 1)).trans r_one.le) (Fin.zero_le _)
  have m_zero : m.2 0 = 0 := (congrArg (fun x => x.2 0) hr1).symm.trans r_zero
  have k_zero : k.2 0 = 0 := (congrArg (fun x => x.2 0) hm).symm.trans m_zero
  have T_zero : T.2 0 = 0 := (congrArg (fun x => x.2 0) hT2).trans k_zero
  -- so the long edge of `T` has level `0 → 1`, and cannot be coCartesian
  have long : ((lmNerve.{u} ⊗ Δ[1] : SSet.{u}).δ 1 T).2 = yonedaEquiv (𝟙 Δ[1]) :=
    stdSimplex.ext _ _ fun i => by
      fin_cases i
      exacts [T_zero, T_two]
  generalize (lmNerve.{u} ⊗ Δ[1] : SSet.{u}).δ 1 T = e at hcart long
  obtain ⟨e₁, e₂⟩ := e
  obtain rfl : e₂ = yonedaEquiv (𝟙 Δ[1]) := long
  rw [(Category.comp_id (fst lmNerve.{u} Δ[1])).symm] at hcart
  exact absurd hcart (not_isCocartesianEdge_fst_comp _ _)

end SSet

namespace SSet.FreeModuleModel

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory

section Arrows
variable {D : Type} [Category.{0} D]

private theorem arrow_conj {a b a' b' : D}
    (u : a ⟶ b) (ha : a' = a) (hb : b = b') :
    Arrow.mk (eqToHom ha ≫ u ≫ eqToHom hb) =
      Arrow.mk u := by
  obtain rfl := ha
  obtain rfl := hb
  simp

private theorem arrow_comp {a₀ a₁ a₂ b₀ b₁ b₂ : D}
    (p : a₀ ⟶ a₁) (q : a₁ ⟶ a₂) (r : b₀ ⟶ b₁) (s : b₁ ⟶ b₂)
    (hpr : Arrow.mk p = Arrow.mk r)
    (hqs : Arrow.mk q = Arrow.mk s) :
    Arrow.mk (p ≫ q) = Arrow.mk (r ≫ s) := by
  obtain ⟨rfl, rfl, epr⟩ := (Arrow.mk_eq_mk_iff _ _).1 hpr
  obtain ⟨_, rfl, eqs⟩ := (Arrow.mk_eq_mk_iff _ _).1 hqs
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at epr eqs
  subst epr
  subst eqs
  rfl

private theorem arrow_map {E : Type} [Category.{0} E]
    (P : D ⥤ E) {a b a' b' : D} {u : a ⟶ b} {v : a' ⟶ b'}
    (huv : Arrow.mk u = Arrow.mk v) :
    Arrow.mk (P.map u) = Arrow.mk (P.map v) :=
  congrArg (fun w : Arrow D => Arrow.mk (P.map w.hom)) huv

private theorem arrow_eq {s t : D} {u v : s ⟶ t}
    (huv : Arrow.mk u = Arrow.mk v) : u = v := by
  obtain ⟨_, _, euv⟩ := (Arrow.mk_eq_mk_iff _ _).1 huv
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using euv

end Arrows

/-- The 1-categorical notion of a `P`-coCartesian morphism `u : a ⟶ b`: each `v` out of `a`
factors uniquely through `u` over any prescribed factorisation of `P.map v` through `P.map u`. -/
private def IsStrongCocart
    {D E : Type} [Category.{0} D] [Category.{0} E]
    (P : D ⥤ E) {a b : D} (u : a ⟶ b) : Prop :=
  ∀ {c : D} (v : a ⟶ c) (β : P.obj b ⟶ P.obj c), P.map u ≫ β = P.map v →
    ∃! t : b ⟶ c, u ≫ t = v ∧ P.map t = β

private theorem IsStrongCocart.of_arrow
    {D E : Type} [Category.{0} D] [Category.{0} E]
    {P : D ⥤ E} {a b a' b' : D} {u : a ⟶ b} {u' : a' ⟶ b'}
    (hu : IsStrongCocart P u) (same : Arrow.mk u' = Arrow.mk u) :
    IsStrongCocart P u' := by
  obtain ⟨rfl, rfl, euu⟩ := (Arrow.mk_eq_mk_iff _ _).1 same
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at euu
  rwa [euu]

section Horn
variable {D E : Type} [Category.{0} D] [Category.{0} E] {m : ℕ}

/-- A monotone map `g` whose image omits some nonzero vertex, seen as a simplex of the horn
`Λ[m+2, 0]`. -/
private def hs {r : ℕ} (g : ⦋r⦌ ⟶ ⦋m + 2⦌)
    (hg : ∃ c, c ≠ 0 ∧ ∀ i, g.toOrderHom i ≠ c) :
    (Λ[m + 2, 0] : SSet.{0}) _⦋r⦌ :=
  ⟨stdSimplex.objMk g.toOrderHom, by
    rw [mem_horn_iff_notMem_range]
    obtain ⟨c, c₀, avoid⟩ := hg
    exact ⟨c, c₀, fun ⟨i, hi⟩ => avoid i hi⟩⟩

variable (κ : (Λ[m + 2, 0] : SSet.{0}) ⟶ nerve D)

/-- The image under `κ` of the edge `i → i'` of a simplex `s` of the horn, as an object of the
arrow category. -/
def ar {r : ℕ} (s : (Λ[m + 2, 0] : SSet.{0}) _⦋r⦌)
    (i i' : Fin (r + 1)) (hi : i ≤ i') : Arrow D :=
  Arrow.mk ((κ.app _ s).map (homOfLE hi))

theorem ar_map {r r' : ℕ} (s : (Λ[m + 2, 0] : SSet.{0}) _⦋r⦌)
    (g : ⦋r'⦌ ⟶ ⦋r⦌) (i i' : Fin (r' + 1)) (hi : i ≤ i') :
    ar κ ((Λ[m + 2, 0] : SSet.{0}).map g.op s) i i' hi =
      ar κ s (g.toOrderHom i) (g.toOrderHom i') (g.toOrderHom.monotone hi) := by
  unfold ar
  rw [NatTrans.naturality_apply]
  rfl

theorem ar_eq_of {r r' : ℕ} (s : (Λ[m + 2, 0] : SSet.{0}) _⦋r⦌)
    (s' : (Λ[m + 2, 0] : SSet.{0}) _⦋r'⦌)
    (i i' : Fin (r + 1)) (hi : i ≤ i')
    (j j' : Fin (r' + 1)) (hj : j ≤ j')
    (hsrc : s.1 i = s'.1 j) (htgt : s.1 i' = s'.1 j') :
    ar κ s i i' hi = ar κ s' j j' hj := by
  have sameEdge : (Λ[m + 2, 0] : SSet.{0}).map (SimplexCategory.mkOfLe i i' hi).op s =
      (Λ[m + 2, 0] : SSet.{0}).map (SimplexCategory.mkOfLe j j' hj).op s' :=
    Subtype.ext (DFunLike.ext _ _ fun q => by
      fin_cases q
      · exact hsrc
      · exact htgt)
  have left := ar_map κ s (SimplexCategory.mkOfLe i i' hi) 0 1 (Fin.zero_le _)
  have right := ar_map κ s' (SimplexCategory.mkOfLe j j' hj) 0 1 (Fin.zero_le _)
  rw [sameEdge] at left
  exact left.symm.trans right

theorem one_ne_zero' : (1 : Fin (m + 3)) ≠ 0 := by
  intro bad
  have vals := congrArg Fin.val bad
  simp [Fin.ext_iff] at vals

theorem two_ne_zero' : (2 : Fin (m + 3)) ≠ 0 := by
  intro bad
  have vals := congrArg Fin.val bad
  rw [Fin.val_two] at vals
  simp at vals

theorem one_ne_two' : (1 : Fin (m + 3)) ≠ 2 := by
  intro bad
  have vals := congrArg Fin.val bad
  rw [Fin.val_two] at vals
  simp at vals

/-- A nonzero vertex other than `v`: it is `2` for `v = 1` and `1` otherwise. It also avoids
every `w ≤ v` with `w ≠ 1`. -/
def jOf (v : Fin (m + 3)) : Fin (m + 3) :=
  if v = 1 then 2 else 1

theorem jOf_ne_zero (v : Fin (m + 3)) : jOf v ≠ 0 := by
  by_cases hv : v = 1
  · rw [jOf, if_pos hv]
    exact two_ne_zero'
  · rw [jOf, if_neg hv]
    exact one_ne_zero'

theorem jOf_ne (v : Fin (m + 3)) : jOf v ≠ v := by
  by_cases hv : v = 1
  · rw [jOf, if_pos hv, hv]
    exact one_ne_two'.symm
  · rw [jOf, if_neg hv]
    exact fun bad => hv bad.symm

/-- The `0`-simplex of the horn at `v`. -/
def vtx (v : Fin (m + 3)) :
    (Λ[m + 2, 0] : SSet.{0}) _⦋0⦌ :=
  hs (SimplexCategory.const _ _ v)
    ⟨jOf v, jOf_ne_zero v, fun _ => (jOf_ne v).symm⟩

/-- The object of `D` that `κ` assigns to the vertex `v`. -/
def V (v : Fin (m + 3)) : D :=
  (κ.app _ (vtx v)).obj 0

theorem obj_eq {r : ℕ} (s : (Λ[m + 2, 0] : SSet.{0}) _⦋r⦌)
    (i : Fin (r + 1)) : (κ.app _ s).obj i = V κ (s.1 i) := by
  have same := ar_eq_of κ s (vtx (s.1 i)) i i le_rfl 0 0 le_rfl rfl rfl
  exact congrArg Arrow.left same

/-- The `1`-simplex of the horn from `v` to `w`, given a nonzero vertex distinct from both. -/
def edg (v w : Fin (m + 3)) (hvw : v ≤ w)
    (hc : ∃ c, c ≠ 0 ∧ c ≠ v ∧ c ≠ w) :
    (Λ[m + 2, 0] : SSet.{0}) _⦋1⦌ :=
  hs (SimplexCategory.mkOfLe v w hvw) (by
    obtain ⟨c, c₀, cv, cw⟩ := hc
    exact ⟨c, c₀, fun q => by fin_cases q; exacts [cv.symm, cw.symm]⟩)

/-- The value of `κ` on the edge `v → w`, transported to a morphism between the chosen objects
`V κ v` and `V κ w`. -/
def A (v w : Fin (m + 3)) (hvw : v ≤ w)
    (hc : ∃ c, c ≠ 0 ∧ c ≠ v ∧ c ≠ w) :
    V κ v ⟶ V κ w :=
  eqToHom (obj_eq κ (edg v w hvw hc) 0).symm ≫
    (κ.app _ (edg v w hvw hc)).map (homOfLE (Fin.zero_le 1)) ≫
      eqToHom (obj_eq κ (edg v w hvw hc) 1)

theorem ar_eq_A {r : ℕ} (s : (Λ[m + 2, 0] : SSet.{0}) _⦋r⦌)
    (i i' : Fin (r + 1)) (hi : i ≤ i')
    (hc : ∃ c, c ≠ 0 ∧ c ≠ s.1 i ∧ c ≠ s.1 i') :
    ar κ s i i' hi =
      Arrow.mk (A κ (s.1 i) (s.1 i') (stdSimplex.monotone_apply s.1 hi) hc) := by
  refine Eq.trans ?_ (arrow_conj _ _ _).symm
  exact ar_eq_of κ s (edg (s.1 i) (s.1 i') (stdSimplex.monotone_apply s.1 hi) hc) i i' hi 0 1
    (Fin.zero_le 1) rfl rfl

theorem A_self (v : Fin (m + 3))
    (hc : ∃ c, c ≠ 0 ∧ c ≠ v ∧ c ≠ v) :
    A κ v v le_rfl hc = 𝟙 _ := by
  have same := ar_eq_A κ (vtx v) 0 0 le_rfl hc
  refine arrow_eq ?_
  exact same.symm.trans (congrArg Arrow.mk ((κ.app _ (vtx v)).map_id 0))

theorem A_comp (v w z : Fin (m + 3)) (hvw : v ≤ w) (hwz : w ≤ z)
    (c : Fin (m + 3)) (c₀ : c ≠ 0) (cv : c ≠ v) (cw : c ≠ w) (cz : c ≠ z) :
    A κ v w hvw ⟨c, c₀, cv, cw⟩ ≫ A κ w z hwz ⟨c, c₀, cw, cz⟩ =
      A κ v z (hvw.trans hwz) ⟨c, c₀, cv, cz⟩ := by
  let tri := hs (SimplexCategory.mkOfLeComp v w z hvw hwz) ⟨c, c₀, fun q => by
    fin_cases q; exacts [cv.symm, cw.symm, cz.symm]⟩
  have first := ar_eq_A κ tri 0 1 (by decide) ⟨c, c₀, cv, cw⟩
  have second := ar_eq_A κ tri 1 2 (by decide) ⟨c, c₀, cw, cz⟩
  have long := ar_eq_A κ tri 0 2 (by decide) ⟨c, c₀, cv, cz⟩
  have split := congrArg Arrow.mk ((κ.app _ tri).map_comp
    (homOfLE (by decide : (0 : Fin 3) ≤ 1)) (homOfLE (by decide : (1 : Fin 3) ≤ 2)))
  refine arrow_eq ?_
  exact (arrow_comp _ _ _ _ first.symm second.symm).trans (split.symm.trans long)

theorem jOf_ne_of {v w : Fin (m + 3)}
    (hv : v ≠ 1) (hvw : v ≤ w) : jOf w ≠ v := by
  by_cases hw : w = 1
  · rw [jOf, if_pos hw]
    subst hw
    intro bad
    have small : v.val ≤ 1 := by simpa [Fin.le_iff_val_le_val] using hvw
    have vals := congrArg Fin.val bad
    rw [Fin.val_two] at vals
    omega
  · rw [jOf, if_neg hw]
    exact fun bad => hv bad.symm

theorem eq_zero_of_le_one {v : Fin (m + 3)}
    (hv : v ≠ 1) (hle : v ≤ 1) : v = 0 := by
  have small : v.val ≤ 1 := by simpa [Fin.le_iff_val_le_val] using hle
  have notOne : v.val ≠ 1 := fun bad => hv (Fin.ext (by simpa using bad))
  refine Fin.ext ?_
  rw [Fin.val_zero]
  omega

end Horn

section Lift
variable {D E : Type} [Category.{0} D] [Category.{0} E] (P : D ⥤ E)

/-- If `u` is coCartesian for `P` in the 1-categorical sense, then the edge of `N(D)` it defines
is coCartesian for `N(P)`. -/
theorem isCocartesianEdge_nerveMap {a b : D} (u : a ⟶ b)
    (hu : IsStrongCocart P u) :
    IsCocartesianEdge (nerveMap P)
      (ComposableArrows.mk₁ u : (nerve D) _⦋1⦌) := by
  intro m κ tgt hκ comm
  obtain ⟨H, rfl⟩ := yonedaEquiv.symm.surjective tgt
  -- The square says that `P` carries the arrows of `κ` to those of `H`.
  have arrows : ∀ {r : ℕ} (s : (Λ[m + 2, 0] : SSet.{0}) _⦋r⦌) (i i' : Fin (r + 1))
      (hi : i ≤ i'), Arrow.mk (P.map (ar κ s i i' hi).hom) =
        Arrow.mk (H.map (homOfLE (stdSimplex.monotone_apply s.1 hi))) := fun s i i' hi =>
    congrArg (fun φ => Arrow.mk ((φ.app _ s : ComposableArrows E _).map (homOfLE hi))) comm.w
  have onVert : ∀ v, P.obj (V κ v) = H.obj v := fun v =>
    congrArg Arrow.left (arrows (vtx v) 0 0 le_rfl)
  have onEdge : ∀ v w hvw hc,
      Arrow.mk (P.map (A κ v w hvw hc)) = Arrow.mk (H.map (homOfLE hvw)) := by
    intro v w hvw hc
    exact (arrow_map P (ar_eq_A κ (edg v w hvw hc) 0 1 (Fin.zero_le 1) hc).symm).trans
      (arrows (edg v w hvw hc) 0 1 (Fin.zero_le 1))
  have free₀₁ : ∃ c, c ≠ 0 ∧ c ≠ (0 : Fin (m + 3)) ∧ c ≠ 1 :=
    ⟨2, two_ne_zero', two_ne_zero', fun bad => one_ne_two' bad.symm⟩
  -- The initial edge of the horn is `u`, hence coCartesian.
  have initial : IsStrongCocart P (A κ 0 1 (Fin.zero_le 1) free₀₁) := by
    refine hu.of_arrow ((ar_eq_A κ (edg 0 1 (Fin.zero_le 1) free₀₁) 0 1 (Fin.zero_le 1)
      free₀₁).symm.trans ?_)
    have sameEdge : horn.edge (m + 2) 0 0 1 (Fin.zero_le _) (by
        rw [Finset.insert_eq_of_mem
          (Finset.mem_insert_self _ _)]
        exact Finset.card_le_two.trans (by omega)) = edg 0 1 (Fin.zero_le 1) free₀₁ :=
      Subtype.ext (DFunLike.ext _ _ fun q => by
        fin_cases q <;> rfl)
    unfold ar
    rw [← sameEdge, hκ]
    rfl
  let θ : ∀ v, (1 : Fin (m + 3)) ≤ v → (P.obj (V κ 1) ⟶ P.obj (V κ v)) := fun v hv =>
    eqToHom (onVert 1) ≫ H.map (homOfLE hv) ≫ eqToHom (onVert v).symm
  have free : ∀ v : Fin (m + 3), ∃ c, c ≠ 0 ∧ c ≠ (0 : Fin (m + 3)) ∧ c ≠ v := fun v =>
    ⟨jOf v, jOf_ne_zero v, jOf_ne_zero v, jOf_ne v⟩
  -- Its universal property supplies the morphisms out of the vertex `1`.
  have factor : ∀ v (hv : (1 : Fin (m + 3)) ≤ v), ∃! t : V κ 1 ⟶ V κ v,
      A κ 0 1 (Fin.zero_le 1) free₀₁ ≫ t = A κ 0 v (Fin.zero_le v) (free v) ∧
        P.map t = θ v hv := by
    intro v hv
    refine initial _ _ (arrow_eq ?_)
    refine (arrow_comp _ _ _ _ (onEdge _ _ _ _) (arrow_conj _ _ _)).trans ?_
    refine Eq.trans ?_ (onEdge _ _ _ _).symm
    exact congrArg Arrow.mk (H.map_comp _ _).symm
  choose L hL using factor
  -- All morphisms of the filler: new ones out of `1`, those of the horn elsewhere.
  let W : ∀ v w : Fin (m + 3), v ≤ w → (V κ v ⟶ V κ w) := fun v w hvw =>
    if hv : v = 1 then eqToHom (congrArg (V κ) hv) ≫ L w (hv ▸ hvw) ≫ 𝟙 _
    else A κ v w hvw ⟨jOf w, jOf_ne_zero w, jOf_ne_of hv hvw, jOf_ne w⟩
  have W_one : ∀ w hw, W 1 w hw = L w hw := fun w hw => by
    simp only [W, dif_pos rfl, eqToHom_refl, Category.id_comp, Category.comp_id]
  have W_ne : ∀ v w hvw (hv : v ≠ 1), W v w hvw =
      A κ v w hvw ⟨jOf w, jOf_ne_zero w, jOf_ne_of hv hvw, jOf_ne w⟩ := fun v w hvw hv => by
    simp only [W, dif_neg hv]
  -- On edges already in the horn, nothing has changed.
  have W_eq_A : ∀ v w hvw (c : Fin (m + 3)) (c₀ : c ≠ 0) (cv : c ≠ v) (cw : c ≠ w),
      W v w hvw = A κ v w hvw ⟨c, c₀, cv, cw⟩ := by
    intro v w hvw c c₀ cv cw
    by_cases hv : v = 1
    · subst hv
      rw [W_one]
      refine ((hL w hvw).2 _ ⟨?_, ?_⟩).symm
      · exact A_comp κ 0 1 w (Fin.zero_le 1) hvw c c₀ c₀ cv cw
      · exact arrow_eq ((onEdge _ _ _ _).trans (arrow_conj _ _ _).symm)
    · rw [W_ne v w hvw hv]
  have W_over : ∀ v w hvw, Arrow.mk (P.map (W v w hvw)) = Arrow.mk (H.map (homOfLE hvw)) := by
    intro v w hvw
    by_cases hv : v = 1
    · subst hv
      rw [W_one, (hL w hvw).1.2, arrow_conj]
    · rw [W_ne v w hvw hv]
      exact onEdge _ _ _ _
  have fromZero : ∀ w z (hwz : w ≤ z), A κ 0 w (Fin.zero_le w) (free w) ≫ W w z hwz =
      A κ 0 z (Fin.zero_le z) (free z) := by
    intro w z hwz
    by_cases hw : w = 1
    · subst hw
      rw [W_one]
      exact (hL z hwz).1.1
    · rw [W_ne w z hwz hw]
      exact A_comp κ 0 w z _ hwz (jOf z) (jOf_ne_zero z) (jOf_ne_zero z) (jOf_ne_of hw hwz)
        (jOf_ne z)
  let S : ComposableArrows D (m + 2) :=
    { obj := V κ
      map := fun {v w} φ => W v w (leOfHom φ)
      map_id := fun v => by
        by_cases hv : v = 1
        · subst hv
          rw [W_one]
          refine ((hL 1 le_rfl).2 _ ⟨Category.comp_id _, ?_⟩).symm
          simp only [θ]
          erw [H.map_id]
          simp
        · rw [W_ne v v le_rfl hv]
          exact A_self κ v _
      map_comp := fun {v w z} φ ψ => by
        have hvw := leOfHom φ
        have hwz := leOfHom ψ
        by_cases hv : v = 1
        · subst hv
          rw [W_one, W_one]
          refine ((hL z _).2 _ ⟨?_, ?_⟩).symm
          · rw [← Category.assoc, (hL w hvw).1.1]
            exact fromZero w z hwz
          · refine arrow_eq ?_
            rw [Functor.map_comp]
            refine (arrow_comp _ _ (H.map (homOfLE hvw)) _ ?_ (W_over w z hwz)).trans ?_
            · rw [← W_one w hvw]
              exact W_over 1 w hvw
            · exact (congrArg Arrow.mk (H.map_comp _ _).symm).trans (arrow_conj _ _ _).symm
        · by_cases hw : w = 1
          · subst hw
            obtain rfl : v = 0 := eq_zero_of_le_one hv hvw
            rw [W_ne 0 z _ hv, W_ne 0 1 _ hv, W_one]
            exact (hL z hwz).1.1.symm
          · rw [W_ne v w hvw hv, W_ne w z hwz hw, W_ne v z _ hv]
            exact (A_comp κ v w z hvw hwz (jOf z) (jOf_ne_zero z) (jOf_ne_of hv (hvw.trans hwz))
              (jOf_ne_of hw hwz) (jOf_ne z)).symm }
  refine CommSq.HasLift.mk'
    (CommSq.LiftStruct.mk ((SSet.yonedaEquiv (X := nerve D) (n := ⦋m + 2⦌)).symm S) ?_ ?_)
  · -- The filler restricts to `κ` on the horn.
    ext Y s
    induction Y using Opposite.rec with | op Y => ?_
    obtain ⟨r⟩ := Y
    obtain ⟨c, c₀, avoid⟩ := (mem_horn_iff_notMem_range _ _).1 s.2
    change (_ : ComposableArrows D r) = _
    refine CategoryTheory.Functor.ext (fun i => (obj_eq κ s i).symm) (fun i i' φ => ?_)
    have cs : ∀ i, c ≠ s.1 i := fun i bad => avoid ⟨i, bad.symm⟩
    obtain ⟨_, _, same⟩ := (Arrow.mk_eq_mk_iff _ _).1 ((congrArg Arrow.mk
      (W_eq_A (s.1 i) (s.1 i') (stdSimplex.monotone_apply s.1 (leOfHom φ)) c c₀ (cs i)
        (cs i'))).trans (ar_eq_A κ s i i' (leOfHom φ) ⟨c, c₀, cs i, cs i'⟩).symm)
    exact same
  · -- The filler lies over `H`.
    apply SSet.yonedaEquiv.injective
    simp only [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    change (_ : ComposableArrows E (m + 2)) = _
    refine CategoryTheory.Functor.ext (fun v => onVert v) (fun v w φ => ?_)
    obtain ⟨_, _, same⟩ := (Arrow.mk_eq_mk_iff _ _).1 (W_over v w (leOfHom φ))
    exact same

end Lift

section Transfer

/-- The comparison map from `K` to its universe lift `ULift K`. -/
def up (K : SSet.{0}) :
    K ⟶ uliftFunctor.{0}.obj K where
  app _ := TypeCat.ofHom ULift.up

/-- The comparison map from the universe lift `ULift K` back to `K`. -/
def down (K : SSet.{0}) :
    uliftFunctor.{0}.obj K ⟶ K where
  app _ := TypeCat.ofHom ULift.down

theorem up_down (K : SSet.{0}) :
    up K ≫ down K = 𝟙 K := rfl

theorem down_up (K : SSet.{0}) :
    down K ≫ up K = 𝟙 _ := rfl

theorem isCocartesianEdge_comp_up {K L : SSet.{0}} (f : K ⟶ L) (a : K _⦋1⦌)
    (ha : IsCocartesianEdge f a) :
    IsCocartesianEdge (f ≫ up L) a := by
  intro n σ τ hσ sq
  have hw : σ ≫ f = Λ[n + 2, 0].ι ≫ τ ≫ down L := by
    calc σ ≫ f = (σ ≫ f ≫ up L) ≫ down L := by
          rw [Category.assoc, Category.assoc, up_down, Category.comp_id]
      _ = (Λ[n + 2, 0].ι ≫ τ) ≫ down L := by rw [sq.w]
      _ = Λ[n + 2, 0].ι ≫ τ ≫ down L := Category.assoc _ _ _
  obtain ⟨⟨l⟩⟩ := ha n σ (τ ≫ down L) hσ ⟨hw⟩
  have hr : l.l ≫ f ≫ up L = τ := by
    calc l.l ≫ f ≫ up L = (l.l ≫ f) ≫ up L := (Category.assoc _ _ _).symm
      _ = (τ ≫ down L) ≫ up L := by rw [l.fac_right]
      _ = τ := by rw [Category.assoc, down_up, Category.comp_id]
  exact CommSq.HasLift.mk' (CommSq.LiftStruct.mk l.l l.fac_left hr)

end Transfer

section Model

theorem list_eq {d : ℕ} {xs : List (Fin d)} (nd : xs.Nodup) (c : Fin d)
    (Q : Prop) [Decidable Q] (mem : ∀ i, i ∈ xs ↔ i = c ∧ Q) :
    xs = if Q then [c] else [] := by
  rcases xs with _ | ⟨a, _ | ⟨b, t⟩⟩
  · have hQ : ¬Q := fun hQ => absurd ((mem c).2 ⟨rfl, hQ⟩) (by simp)
    rw [if_neg hQ]
  · obtain ⟨ha, hQ⟩ := (mem a).1 (by simp)
    rw [if_pos hQ, ha]
  · have ha := ((mem a).1 (by simp)).1
    have hb := ((mem b).1 (by simp)).1
    rw [ha, hb] at nd
    simp at nd

/-- The pushforward of a family of integers: over each `k`, add up the labels in the ordered
fibre of `k`. -/
def push {a b : ℕ} (φ : Ass.Hom a b) (v : Fin a → ℤ) (k : Fin b) : ℤ :=
  ((φ.fibre k).map v).sum

/-- The functor `Assoc^⊗ → Set` sending `⟨n⟩` to `ℤⁿ` and acting on maps by summation over
ordered fibres. -/
def sumFunctor :
    Assoc ⥤ Type where
  obj n := Fin (show ℕ from n) → ℤ
  map f := TypeCat.ofHom (push f)
  map_id n := by
    ext v i
    change (([i] : List (Fin _)).map v).sum = v i
    simp
  map_comp f g := by
    ext v i
    change (((Ass.Hom.fibre g i).flatMap (Ass.Hom.fibre f)).map v).sum =
      ((Ass.Hom.fibre g i).map (push f v)).sum
    induction Ass.Hom.fibre g i with
    | nil => rfl
    | cons a t ih => simp [List.flatMap_cons, ih, push]

/-- The `LM`-monoid in `(Set, ×)` given by the additive monoid `ℤ` translating the set `ℤ`,
as a functor `LM^⊗ → Set`. -/
abbrev modF :
    LM ⥤ Type :=
  LM.toAss ⋙ sumFunctor

/-- The category of elements `O^⊗ = ∫ modF`: the action of `ℤ` on `ℤ`, seen as a discrete
left-tensored category. -/
abbrev Ob : Type := modF.Elements

/-- The structure functor from `O^⊗` to `Fin∗`. -/
abbrev PiF :
    Ob ⥤ FinPointed :=
  CategoryOfElements.π modF ⋙ LM.toAss ⋙ Ass.toFinPointed

/-- The morphism of `O^⊗` with source `(a, v)` that lies over `φ : a ⟶ b`. -/
abbrev eHom {a b : LM} (φ : a ⟶ b) (v : modF.obj a) :
    modF.elementsMk a v ⟶ modF.elementsMk b (modF.map φ v) :=
  CategoryOfElements.homMk _ _ φ rfl

end Model

section Morphism

/-- Two maps of `Assoc^⊗` with equal ordered fibres are equal. -/
theorem assHom_ext_fibre {r d : ℕ} {φ ψ : Ass.Hom r d}
    (hfib : φ.fibre = ψ.fibre) : φ = ψ := by
  have key : ∀ (x : Option (Fin r)) (a : Fin d),
      φ.toFinPointed.hom.toFun x = some a ↔ ψ.toFinPointed.hom.toFun x = some a := by
    intro x a
    cases x with
    | none =>
      exact ⟨fun w => (ψ.toFinPointed.hom.map_point.trans
          φ.toFinPointed.hom.map_point.symm).trans w,
        fun w => (φ.toFinPointed.hom.map_point.trans
          ψ.toFinPointed.hom.map_point.symm).trans w⟩
    | some i =>
      have hi : i ∈ φ.fibre a ↔ i ∈ ψ.fibre a := by rw [hfib]
      exact (φ.mem_fibre i a).symm.trans (hi.trans (ψ.mem_fibre i a))
  refine Ass.Hom.ext ?_ hfib
  ext x a
  exact key x a

/-- A based map `γ : ⟨1⟩ → ⟨d⟩` lifts to `Assoc^⊗`: its fibres have at most one point, so there
is nothing to order. -/
def assOfOne {d : ℕ} (γ : FinPointed.of 1 ⟶ FinPointed.of d) :
    Ass.Hom 1 d where
  toFinPointed := γ
  fibre j := if γ.hom.toFun (some 0) = some j then [0] else []
  nodup j := by
    split_ifs
    · exact List.nodup_singleton _
    · exact List.nodup_nil
  mem_fibre c j := by
    obtain rfl : c = 0 := Subsingleton.elim _ _
    split_ifs with hj <;> simp [hj]

theorem assOfOne_fibre {d : ℕ} (γ : FinPointed.of 1 ⟶ FinPointed.of d) (j : Fin d) :
    (assOfOne γ).fibre j = if γ.hom.toFun (some 0) = some j then [0] else [] :=
  rfl

/-- Every map of `Assoc^⊗` with source `⟨1⟩` arises from its based map through `assOfOne`. -/
theorem eq_assOfOne {n : ℕ} (f : Ass.Hom 1 n) : f = assOfOne f.toFinPointed := by
  refine assHom_ext_fibre (funext fun k => list_eq (f.nodup k) 0 _ fun i => ?_)
  rw [f.mem_fibre, Subsingleton.elim i 0]
  simp

/-- If `φ : ⟨r⟩ → ⟨1⟩` has fibre `[c]` and `ψ` lies over `φ` followed by `γ`, then each fibre
of `ψ` is `[c]` or empty, according to `γ`. -/
theorem fibre_of_comp {r d : ℕ} (φ : Ass.Hom r 1) (c : Fin r) (hφ : φ.fibre 0 = [c])
    (ψ : Ass.Hom r d) (γ : FinPointed.of 1 ⟶ FinPointed.of d)
    (hψ : φ.toFinPointed ≫ γ = ψ.toFinPointed) (j : Fin d) :
    ψ.fibre j = if γ.hom.toFun (some 0) = some j then [c] else [] := by
  have hin : ∀ i, φ.toFinPointed.hom.toFun (some i) = some 0 ↔ i = c := fun i =>
    (φ.mem_fibre i 0).symm.trans (by rw [hφ, List.mem_singleton])
  refine list_eq (ψ.nodup j) c _ fun i => ?_
  rw [ψ.mem_fibre, ← hψ]
  change γ.hom.toFun (φ.toFinPointed.hom.toFun (some i)) = some j ↔ _
  by_cases hi : i = c
  · have hs : φ.toFinPointed.hom.toFun (some i) = some 0 := (hin i).2 hi
    subst hi
    simp [hs]
  · have hn : φ.toFinPointed.hom.toFun (some i) = none := by
      cases hx : φ.toFinPointed.hom.toFun (some i) with
      | none => rfl
      | some e =>
        obtain rfl : e = 0 := Subsingleton.elim _ _
        exact absurd ((hin i).1 hx) hi
    rw [hn, γ.hom.map_point]
    simp [hi]

theorem modF_map_apply {a b : LM} (φ : a ⟶ b) (v : Fin a.n → ℤ) :
    modF.map φ v = push φ.toAss v :=
  rfl

/-- If a map to a single colour `κ` has fibre `[p]`, then `p` is coloured by `κ`. -/
theorem col_of_fibre {a : LM} {κ : LM.Color} (φ : a ⟶ LM.ofColor κ) (p : Fin a.n)
    (hφ : φ.toAss.fibre (0 : Fin 1) = [p]) : a.col p = κ := by
  obtain ⟨r, hr⟩ := φ.coloring (0 : Fin 1)
  rw [hφ] at hr
  change [a.col p] = List.replicate r .a ++ if κ = .m then [.m] else [] at hr
  cases κ <;> rcases r with _ | _ | r <;> simp_all [List.replicate_succ]

/-- In `∫ modF`, a map to a single colour whose fibre is one point is strongly coCartesian
for `PiF`. -/
theorem isStrongCocart_homMk {a : LM} (v : Fin a.n → ℤ) {κ : LM.Color}
    (φ : a ⟶ LM.ofColor κ) (p : Fin a.n) (hφ : φ.toAss.fibre (0 : Fin 1) = [p])
    (w : Fin 1 → ℤ) (hw : modF.map φ v = w) :
    IsStrongCocart PiF (CategoryOfElements.homMk (modF.elementsMk a v)
      (modF.elementsMk (LM.ofColor κ) w) φ hw) := by
  intro b ψ γ hγ
  revert hγ
  change FinPointed.of 1 ⟶ FinPointed.of b.1.n at γ
  intro hγ
  have hover : φ.toAss.toFinPointed ≫ γ = ψ.1.toAss.toFinPointed := hγ
  have fibψ : ∀ j : Fin b.1.n, ψ.1.toAss.fibre j =
      if γ.hom.toFun (some 0) = some j then [p] else [] :=
    fibre_of_comp φ.toAss p hφ ψ.1.toAss γ hover
  have fibγ : ∀ j : Fin b.1.n, (assOfOne γ).fibre j =
      if γ.hom.toFun (some 0) = some j then [0] else [] := fun _ => rfl
  have hcol := col_of_fibre φ p hφ
  -- the factorisation in `LM^⊗`
  let G : LM.ofColor κ ⟶ b.1 := ⟨assOfOne γ, fun j => by
    obtain ⟨r, hr⟩ := ψ.1.coloring j
    refine ⟨r, Eq.trans ?_ hr⟩
    change ((assOfOne γ).fibre j).map (fun _ => κ) = (ψ.1.toAss.fibre j).map a.col
    rw [fibγ, fibψ]
    split_ifs <;> simp [hcol]⟩
  -- it carries the label `w` to the label of `b`
  have labb : b.2 = push ψ.1.toAss v := ψ.2.symm
  have hwv : w 0 = v p := by
    rw [← hw, modF_map_apply]
    simp [push, hφ]
  refine ⟨CategoryOfElements.homMk _ _ G ?_, ⟨?_, rfl⟩, ?_⟩
  · change push (assOfOne γ) w = b.2
    rw [labb]
    funext j
    simp only [push]
    rw [fibγ, fibψ]
    split_ifs <;> simp [hwv]
  · refine CategoryOfElements.ext _ _ _ (LM.Hom.ext (assHom_ext_fibre (funext fun j => ?_)))
    change ((assOfOne γ).fibre j).flatMap φ.toAss.fibre = ψ.1.toAss.fibre j
    rw [fibγ, fibψ]
    split_ifs
    · change φ.toAss.fibre (0 : Fin 1) ++ [] = [p]
      rw [hφ, List.append_nil]
    · rfl
  · rintro u ⟨-, hu'⟩
    refine CategoryOfElements.ext _ _ _
      (LM.Hom.ext ?_)
    change u.1.toAss = assOfOne γ
    rw [eq_assOfOne u.1.toAss]
    congr 1

/-- The projection `q : N(∫ modF) → LM^⊗` exhibiting `ℤ`, with its translation action of `ℤ`,
as a discrete left-tensored category. -/
def qZ :
    nerve Ob ⟶ lmNerve.{0} :=
  nerveMap (CategoryOfElements.π modF) ≫ up (nerve LM)

theorem qZ_comp_lmProj :
    qZ ≫ lmProj.{0} = nerveMap PiF ≫ up (nerve FinPointed) :=
  rfl

/-- The object `(a, v)` as a vertex of `N(∫ modF)`. -/
abbrev vx (a : LM) (v : Fin a.n → ℤ) : (nerve Ob) _⦋0⦌ :=
  nerveEquiv.symm (modF.elementsMk a v)

theorem qZ_vx (a : LM) (v : Fin a.n → ℤ) :
    qZ.app _ (vx a v) = lmVertex a :=
  ULift.ext _ _ <| ComposableArrows.ext₀ rfl

theorem qZ_edgeMk {a b : Ob} (φ : a ⟶ b) :
    qZ.app _ (nerve.edgeMk φ).edge = lmEdge φ.1 :=
  ULift.ext _ _ (nerveMap_app_mk₁ (CategoryOfElements.π modF) φ)

theorem arrow_of_qZ {a b : Ob} (φ : a ⟶ b) {c d : LM} (ψ : c ⟶ d)
    (over : qZ.app _ (nerve.edgeMk φ).edge = lmEdge ψ) :
    Arrow.mk φ.1 = Arrow.mk ψ := by
  have same := (qZ_edgeMk φ).symm.trans over
  exact congrArg ComposableArrows.arrowEquiv (congrArg ULift.down same)

/-- The edge of `N(∫ modF)` from `(a, v)` to `(b, w)` lying over `φ`, where `w` is the
pushforward of `v`. -/
abbrev edα {a b : LM} (φ : a ⟶ b) (v : Fin a.n → ℤ) (w : Fin b.n → ℤ)
    (hw : push φ.toAss v = w) : Edge (vx a v) (vx b w) :=
  nerve.edgeMk (CategoryOfElements.homMk (modF.elementsMk a v) (modF.elementsMk b w) φ hw)

theorem inert_of_fibre {r : ℕ} (φ : Ass.Hom r 1) (p : Fin r) (hφ : φ.fibre 0 = [p]) :
    FinPointed.inert φ.toFinPointed := fun k => by
  obtain rfl : k = 0 := Subsingleton.elim _ _
  refine ⟨some p, (φ.mem_fibre p 0).1 (by simp [hφ]), fun y hy => ?_⟩
  cases y with
  | none => exact absurd (φ.toFinPointed.hom.map_point.symm.trans hy) (by simp)
  | some i =>
    have hm := (φ.mem_fibre i 0).2 hy
    rw [hφ] at hm
    rw [List.mem_singleton.1 hm]

/-- When `φ` maps to one colour with a one-point fibre, the edge `edα φ` is inert over `φ`. -/
theorem isInertOverLM_edα {a : LM} {κ : LM.Color} (φ : a ⟶ LM.ofColor κ) (p : Fin a.n)
    (hφ : φ.toAss.fibre (0 : Fin 1) = [p]) (v : Fin a.n → ℤ) (w : Fin 1 → ℤ)
    (hw : push φ.toAss v = w) : IsInertOverLM qZ φ (edα φ v w hw).edge := by
  refine ⟨qZ_edgeMk _, inert_of_fibre φ.toAss p hφ, ?_⟩
  rw [qZ_comp_lmProj]
  refine isCocartesianEdge_comp_up _ _ ?_
  exact isCocartesianEdge_nerveMap PiF _ (isStrongCocart_homMk v φ p hφ w hw)

/-- Model: the inert map to the algebra colour keeps the label `v 0`. -/
private theorem push_inertA (v : Fin 2 → ℤ) :
    push (LM.inertA 0).toAss v = fun _ => v 0 := by
  funext _
  change ([(0 : Fin 2)].map v).sum = v 0
  simp only [Fin.isValue, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

theorem push_inertM (v : Fin 2 → ℤ) :
    push LM.inertM.toAss v = fun _ => v 1 := by
  funext i
  change ([(1 : Fin 2)].map v).sum = v 1
  simp

theorem push_act_one (v : Fin 2 → ℤ) :
    push (LM.act 1).toAss v = fun _ => v 0 + v 1 := by
  funext i
  change (((List.finRange 1).map Fin.castSucc ++ [Fin.last 1]).map v).sum = v 0 + v 1
  simp [List.finRange_succ]

/-- The projection `∫ modF → LM^⊗` is a discrete opfibration, so all maps upstairs are strongly
coCartesian for it. -/
theorem isStrongCocart_π {a b : Ob} (φ : a ⟶ b) :
    IsStrongCocart (CategoryOfElements.π modF) φ := by
  intro c ψ γ hγ
  have hlabel : modF.map γ b.2 = c.2 := by
    have hφ : modF.map γ b.2 = modF.map γ (modF.map φ.1 a.2) := congrArg (modF.map γ) φ.2.symm
    have hcomp : modF.map (φ.1 ≫ γ) a.2 = modF.map γ (modF.map φ.1 a.2) :=
      FunctorToTypes.map_comp_apply modF φ.1 γ a.2
    have hψ : modF.map (φ.1 ≫ γ) a.2 = modF.map ψ.1 a.2 :=
      congrArg (fun ρ => modF.map ρ a.2) hγ
    exact (hφ.trans hcomp.symm).trans (hψ.trans ψ.2)
  refine ⟨⟨γ, hlabel⟩, ⟨CategoryOfElements.ext _ _ _ hγ, rfl⟩, ?_⟩
  rintro ρ ⟨-, hρ⟩
  exact CategoryOfElements.ext _ _ _ hρ

/-- All the edges `edα` are coCartesian with respect to `qZ`. -/
theorem isCocartesianEdge_edα {a b : LM} (φ : a ⟶ b) (v : Fin a.n → ℤ) (w : Fin b.n → ℤ)
    (hw : push φ.toAss v = w) : IsCocartesianEdge qZ (edα φ v w hw).edge :=
  isCocartesianEdge_comp_up _ _
    (isCocartesianEdge_nerveMap (CategoryOfElements.π modF) _ (isStrongCocart_π _))

end Morphism

/-- Since `∫ modF → LM^⊗` is a discrete opfibration, `qZ` has only coCartesian edges. -/
private theorem isCocartesianEdge_qZ (a : (nerve Ob) _⦋1⦌) :
    IsCocartesianEdge qZ a := by
  obtain ⟨_, _, ψ, rfl⟩ := ComposableArrows.mk₁_surjective a
  exact isCocartesianEdge_comp_up _ _ <|
    isCocartesianEdge_nerveMap _ _ <| isStrongCocart_π _

/-- CoCartesian edges compose along maps: if `a` is `f`-coCartesian and its image is
`g`-coCartesian, then `a` is coCartesian for `f ≫ g`. -/
private theorem isCocartesianEdge_comp' {K L B : SSet.{0}}
    (f : K ⟶ L) (g : L ⟶ B) (a : K _⦋1⦌)
    (hf : IsCocartesianEdge f a) (hg : IsCocartesianEdge g (f.app _ a)) :
    IsCocartesianEdge (f ≫ g) a := by
  intro r S T hS comm
  -- solve the problem in `L`, and then lift its solution to `K`
  have commL : CommSq (S ≫ f) Λ[r + 2, 0].ι g T := ⟨(Category.assoc _ _ _).trans comm.w⟩
  obtain ⟨⟨low⟩⟩ := hg r (S ≫ f) T (by rw [← hS]; rfl) commL
  obtain ⟨⟨high⟩⟩ := hf r S low.l hS ⟨low.fac_left.symm⟩
  refine ⟨⟨⟨high.l, high.fac_left, ?_⟩⟩⟩
  rw [← Category.assoc, high.fac_right, low.fac_right]

/-- CoCartesian edges are stable under base change: an edge of `K ×_B L` is coCartesian
over `L` as soon as its component in `K` is `f`-coCartesian. -/
private theorem isCocartesianEdge_pullback_snd {K L B : SSet.{0}}
    {f : K ⟶ B} {g : L ⟶ B} {a : (pullback f g) _⦋1⦌}
    (ha : IsCocartesianEdge f ((pullback.fst f g).app _ a)) :
    IsCocartesianEdge (pullback.snd f g) a := by
  intro r S T hS comm
  have outer : (S ≫ pullback.fst f g) ≫ f = Λ[r + 2, 0].ι ≫ T ≫ g := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, comm.w, Category.assoc]
  obtain ⟨⟨fill⟩⟩ := ha r (S ≫ pullback.fst f g) (T ≫ g) (by rw [← hS]; rfl) ⟨outer⟩
  refine ⟨⟨⟨pullback.lift fill.l T fill.fac_right, ?_, pullback.lift_snd _ _ _⟩⟩⟩
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, fill.fac_left]
  · rw [Category.assoc, pullback.lift_snd, comm.w]

/-- The functor named by a vertex of `Fun_B(K, E)` commutes with the maps to `B`. -/
private theorem toHom_comp'' {K B E : SSet.{0}} {f : K ⟶ B} {q : E ⟶ B}
    (s : (relativeFunctorSpace f q) _⦋0⦌) :
    relativeFunctorSpace.toHom s ≫ q = f := by
  have hs := congrArg (fun ψ => yonedaEquiv.symm s ≫ ψ) (pullback.condition
    (f := (ihom K).map q)
    (g := const (X := Δ[0]) (yonedaEquiv (curry (fst K Δ[0] ≫ f)))))
  simp only [← Category.assoc, SSet.yonedaEquiv_symm_comp, comp_const] at hs
  rw [relativeFunctorSpace.toHom, homOfVertex, Category.assoc,
    ← uncurry_natural_right, SSet.yonedaEquiv_symm_comp, hs,
    ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply, uncurry_curry,
    lift_fst_assoc, Category.id_comp]

/-- The constant map at `b` sends each vertex to `b`. -/
private theorem const_app_zero' {K L : SSet.{0}} (b : L _⦋0⦌) (a : K _⦋0⦌) :
    (const b : K ⟶ L).app _ a = b := by
  change L.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op b = b
  have triv : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
  rw [triv, op_id, Functor.map_id_apply]

/-- The zero labelling is pushed forward to the zero labelling. -/
private theorem push_zero {a b : ℕ} (φ : Ass.Hom a b) :
    push φ (fun _ => (0 : ℤ)) = fun _ => 0 := by
  funext j
  change ((φ.fibre j).map fun _ => (0 : ℤ)).sum = 0
  rw [List.map_const', List.sum_replicate]
  exact smul_zero _

/-- The zero section of `∫ modF → LM^⊗`, sending `X` to `(X, 0)`. -/
def secZ : LM ⥤ Ob where
  obj X := modF.elementsMk X fun _ => (0 : ℤ)
  map φ := CategoryOfElements.homMk _ _ φ (push_zero _)

/-- The map of simplicial sets `LM^⊗ → N(∫ modF)` induced by the zero section. -/
def sZ :
    lmNerve.{0} ⟶ nerve Ob :=
  down (nerve LM) ≫ nerveMap secZ

/-- `sZ` followed by `qZ` is the identity. -/
private theorem sZ_qZ :
    sZ ≫ qZ = 𝟙 _ :=
  rfl

/-- `sZ` takes the edge at `φ` to the edge over `φ` between zero labellings. -/
private theorem sZ_lmEdge {X Y : LM} (φ : X ⟶ Y) :
    sZ.app _ (lmEdge φ) =
      (edα φ (fun _ => 0) (fun _ => 0) (push_zero _)).edge := by
  change (nerveMap secZ).app (op ⦋1⦌) (ComposableArrows.mk₁ φ) = _
  exact nerveMap_app_mk₁ secZ φ

/-- The vertex of `LMod(M)` for `qZ` given by the zero section: the module `ℤ` with all
labels `0`. -/
def moduleZ :
    (leftModuleObjects qZ : SSet.{0}) _⦋0⦌ :=
  ⟨vertexOfHom sZ sZ_qZ, mem_largestWith_zero fun a ha => by
    rw [toHom_vertexOfHom]
    exact ⟨ha.1, isCocartesianEdge_comp' qZ lmProj _ (isCocartesianEdge_qZ _) ha.2⟩⟩

/-- The restriction of `moduleZ` to `Assoc^⊗`, which is the unit algebra `0` of `(ℤ, +)`. -/
def algebraZ :
    (assocAlgebras (lmAlgebraProj qZ) : SSet.{0}) _⦋0⦌ :=
  ⟨(leftModuleRestriction qZ).app _ moduleZ, mem_largestWith_zero fun a ha => by
    have back :
        (lmAlgebraProj qZ).app _
          ((relativeFunctorSpace.toHom
            ((leftModuleRestriction qZ).app _ moduleZ)).app _ a) = a :=
      congrArg (fun ψ => ψ.app _ a)
        (toHom_comp'' ((leftModuleRestriction qZ).app _ moduleZ))
    refine ⟨?_, ?_⟩
    · change FinPointed.inert
        (assProj.app _ ((lmAlgebraProj qZ).app _ _)).down.hom
      rw [back]
      exact ha.1
    · refine isCocartesianEdge_comp' _ assProj _
        (isCocartesianEdge_pullback_snd (isCocartesianEdge_qZ _)) ?_
      rw [back]
      exact ha.2⟩

/-- `moduleZ` as a vertex of `LMod_0(M)`, the modules over the unit algebra `0`. -/
def moduleOverZ :
    (leftModuleObjectsOver qZ algebraZ) _⦋0⦌ :=
  pullbackVertex moduleZ
    (stdSimplex.obj₀Equiv.symm 0)
    (const_app_zero' _ _).symm

/-- `moduleOverZ` has underlying section `sZ`. -/
private theorem leftModuleSection_moduleOverZ :
    leftModuleSection qZ moduleOverZ = sZ := by
  rw [leftModuleSection]
  rw [moduleOverZ]
  erw [pullbackVertex_fst]
  exact toHom_vertexOfHom sZ sZ_qZ

/-- In `LM^⊗`, degenerating the vertex `X` gives the edge at `𝟙 X`. -/
private theorem lmNerve_σ_zero_lmVertex (X : LM) :
    lmNerve.{0}.σ 0 (lmVertex X) = lmEdge (𝟙 X) :=
  ULift.ext _ _ <| ComposableArrows.ext₁ rfl rfl <| by
    erw [eqToHom_refl, Category.id_comp]
    erw [Category.comp_id]
    rfl

/-- In `LM^⊗`, the edge at `φ : X ⟶ Y` starts at `X`. -/
private theorem lmNerve_δ_one_lmEdge' {X Y : LM} (φ : X ⟶ Y) :
    lmNerve.{0}.δ 1 (lmEdge φ) = lmVertex X :=
  ULift.ext _ _ <|
    ComposableArrows.ext₀ rfl

/-- The degenerate edge at the value of `sZ` on `X` lies over `𝟙 X`. -/
private theorem qZ_σ_sZ (X : LM) :
    qZ.app _ ((nerve Ob).σ 0 (sZ.app _ (lmVertex X))) = lmEdge (𝟙 X) := by
  rw [σ_naturality_apply]
  exact lmNerve_σ_zero_lmVertex X

/-- For `φ : X ⟶ Y`, the face `δ₂` of the degenerate triangle `σ₀ (sZ φ)` is the
degenerate edge at `sZ X`. -/
private theorem δ_two_σ_sZ {X Y : LM} (φ : X ⟶ Y) :
    (nerve Ob).δ 2 ((nerve Ob).σ 0 (sZ.app _ (lmEdge φ))) =
      (nerve Ob).σ 0 (sZ.app _ (lmVertex X)) := by
  have two_eq : (2 : Fin 3) = Fin.succ 1 := rfl
  have zero_eq : (0 : Fin 2) = Fin.castSucc 0 := rfl
  rw [two_eq, zero_eq, δ_comp_σ_of_gt_apply (by decide), ← δ_naturality_apply,
    lmNerve_δ_one_lmEdge']

/-- Positive instance: take the translation model `qZ`, where `(ℤ, +)` acts on `ℤ`, with the unit
algebra `0` (`algebraZ`) and the module all of whose labels are `0` (`moduleOverZ`). Then `M = 0` is
the free `0`-module on itself by way of its identity, since `(0, 0) → 0 + 0 = 0` is
`qZ`-coCartesian. This rules out a condition that fails for every identity `λ`, such as one with a
non-identity `g` or with its triangles composed in the wrong order.
Catalogue: ht-def-free-module-2. -/
theorem exhibitsFreeModule_qZ_id :
    ExhibitsFreeModule qZ moduleOverZ
      ((nerve Ob).σ 0
        ((leftModuleSection qZ moduleOverZ).app _ (lmVertex (LM.ofColor .m)))) := by
  unfold ExhibitsFreeModule
  rw [leftModuleSection_moduleOverZ]
  refine ⟨qZ_σ_sZ _,
    δ_comp_σ_self_apply (n := 0) 0 _, (nerve Ob).σ 0 (sZ.app _ (lmVertex (LM.tuple 1))),
    (nerve Ob).σ 0 (sZ.app _ (lmEdge (LM.inertA 0))),
    (nerve Ob).σ 0 (sZ.app _ (lmEdge LM.inertM)),
    (nerve Ob).σ 1 (sZ.app _ (lmEdge LM.inertM)),
    (nerve Ob).σ 0 (sZ.app _ (lmEdge (LM.act 1))),
    qZ_σ_sZ _,
    δ_two_σ_sZ _, δ_comp_σ_self_apply (n := 1) 0 _, ?algebraLeg,
    δ_two_σ_sZ _, δ_comp_σ_self_apply (n := 1) 0 _, ?moduleLeg, ?faceZero, ?faceOne,
    δ_two_σ_sZ _, δ_comp_σ_self_apply (n := 1) 0 _, ?action⟩
  case algebraLeg =>
    rw [show (1 : Fin 3) = Fin.succ 0 from rfl, δ_comp_σ_succ_apply, sZ_lmEdge]
    refine isInertOverLM_edα _ 0 rfl _ _ _
  case moduleLeg =>
    rw [show (2 : Fin 3) = Fin.succ 1 from rfl, δ_comp_σ_succ_apply, sZ_lmEdge]
    refine isInertOverLM_edα _ 1 rfl _ _ _
  case faceZero =>
    rw [show (0 : Fin 3) = Fin.castSucc 0 from rfl,
      show (1 : Fin 2) = Fin.succ 0 from rfl,
      δ_comp_σ_of_le_apply (j := (0 : Fin 1)) (i := (0 : Fin 2)) (Fin.zero_le _),
      ← δ_naturality_apply,
      lmNerve_δ_zero_lmEdge]
  case faceOne =>
    rw [show (1 : Fin 3) = Fin.castSucc 1 from rfl,
      δ_comp_σ_self_apply, show (Fin.castSucc 1 : Fin 3) = Fin.succ 0 from rfl,
      δ_comp_σ_succ_apply]
  case action => exact isCocartesianEdge_qZ _

end SSet.FreeModuleModel

namespace SSet.FreeModuleModel

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  TensorProduct

section Operators

variable {Lab : Type} {grp : Lab → AddCommGrpCat.{0}}

/-- Objects of the `LM`-category of operators attached to `grp`: an object `x` of `LM^⊗` whose
points each carry a label. -/
@[nolint unusedArguments]
structure OpObj {Lab : Type}
    (grp : Lab → AddCommGrpCat.{0}) where
  /-- The object of `LM^⊗` lying below. -/
  x : LM
  /-- The labelling of its points. -/
  c : Fin x.n → Lab

/-- The product `∏ᵢ grp(cᵢ)` of the groups labelling an object. -/
abbrev Elt (A : OpObj grp) : Type :=
  ∀ l, grp (A.c l)

/-- Fibrewise multilinearity of `F` over `φ`: the output at `j` is determined by the coordinates in
`φ⁻¹(j)`, and is additive in each one of them. -/
def IsFibMultilinear {X Y : OpObj grp}
    (φ : Ass.Hom X.x.n Y.x.n) (F : Elt X → Elt Y) : Prop :=
  ∀ j, (∀ v w : Elt X, (∀ l ∈ φ.fibre j, v l = w l) → F v j = F w j) ∧
    ∀ (v : Elt X) (l : Fin X.x.n), l ∈ φ.fibre j → ∀ p q : grp (X.c l),
      F (Function.update v l (p + q)) j =
        F (Function.update v l p) j + F (Function.update v l q) j

/-- Morphisms of the category of operators: a morphism of `LM^⊗` together with a map of
coordinates which is fibrewise multilinear over it. -/
@[ext]
structure OpHom (X : OpObj grp) (Y : OpObj grp) where
  /-- The morphism of `LM^⊗` lying below. -/
  α : X.x ⟶ Y.x
  /-- The map on coordinates. -/
  Φ : Elt X → Elt Y
  mult : IsFibMultilinear α.toAss Φ

/-- The identity map is fibrewise multilinear over the identity. -/
private theorem isFibMultilinear_id (A : OpObj grp) :
    IsFibMultilinear (LM.Hom.toAss (𝟙 A.x)) (id : Elt A → Elt A) := by
  intro j
  constructor
  · intro v w agree
    exact agree j (List.mem_singleton_self _)
  · intro v l hl p q
    have hlj : l = j := List.mem_singleton.1 hl
    subst hlj
    simp only [Function.update_self, _root_.id_eq]

/-- Fibrewise multilinear maps are closed under composition. -/
private theorem IsFibMultilinear.comp {A B C : OpObj grp}
    {φ : A.x ⟶ B.x} {ψ : B.x ⟶ C.x} {F : Elt A → Elt B} {G : Elt B → Elt C}
    (hF : IsFibMultilinear φ.toAss F) (hG : IsFibMultilinear ψ.toAss G) :
    IsFibMultilinear (LM.Hom.toAss (φ ≫ ψ)) (G ∘ F) := by
  intro k
  have mem_comp : ∀ l, l ∈ (LM.Hom.toAss (φ ≫ ψ)).fibre k ↔
      ∃ j ∈ ψ.toAss.fibre k, l ∈ φ.toAss.fibre j :=
    fun l => List.mem_flatMap
  constructor
  · intro v w agree
    refine (hG k).1 _ _ fun j hj => ?_
    refine (hF j).1 _ _ fun l hl => ?_
    exact agree l ((mem_comp l).2 ⟨j, hj, hl⟩)
  · intro v l hl p q
    obtain ⟨j₀, hj₀, hl₀⟩ := (mem_comp l).1 hl
    -- Varying the coordinate `l` only affects the coordinate `j₀` as far as `k` is concerned.
    have only_j₀ : ∀ r, G (F (Function.update v l r)) k =
        G (Function.update (F v) j₀ (F (Function.update v l r) j₀)) k := by
      intro r
      refine (hG k).1 _ _ fun j hj => ?_
      rcases eq_or_ne j j₀ with rfl | hjj
      · simp only [Function.update_self]
      · rw [Function.update_of_ne hjj]
        refine (hF j).1 _ _ fun i hi => ?_
        have hil : i ≠ l := by
          intro e
          subst e
          exact hjj (Option.some_injective _
            (((φ.toAss.mem_fibre _ _).1 hi).symm.trans ((φ.toAss.mem_fibre _ _).1 hl₀)))
        rw [Function.update_of_ne hil]
    simp only [Function.comp_apply]
    rw [only_j₀ (p + q), only_j₀ p, only_j₀ q, (hF j₀).2 v l hl₀ p q, (hG k).2 _ j₀ hj₀]

/-- The `LM`-category of operators of `grp`. -/
instance : Category (OpObj grp) where
  Hom := OpHom
  id X := ⟨𝟙 X.x, id, isFibMultilinear_id X⟩
  comp u v := ⟨u.α ≫ v.α, v.Φ ∘ u.Φ, u.mult.comp v.mult⟩
  id_comp _ := OpHom.ext (Category.id_comp _) rfl
  comp_id _ := OpHom.ext (Category.comp_id _) rfl
  assoc _ _ _ := OpHom.ext (Category.assoc _ _ _) rfl

/-- Two morphisms of operators agree once both of their components do. -/
private theorem opHom_ext {A B : OpObj grp} {s t : A ⟶ B}
    (below : OpHom.α s = OpHom.α t) (coords : OpHom.Φ s = OpHom.Φ t) : s = t := by
  exact OpHom.ext below coords

variable (grp) in
/-- The forgetful functor from the category of operators to `LM^⊗`. -/
def opπ : OpObj grp ⥤ LM where
  obj A := A.x
  map f := OpHom.α f

/-- For a fibrewise multilinear map, additivity in a coordinate holds after correcting by
the value at `0`, even when that coordinate is outside the fibre. -/
private theorem IsFibMultilinear.add_update {A B : OpObj grp}
    {φ : Ass.Hom A.x.n B.x.n} {F : Elt A → Elt B} (hF : IsFibMultilinear φ F)
    (j : Fin B.x.n) (v : Elt A) (l : Fin A.x.n) (p q : grp (A.c l)) :
    F (Function.update v l (p + q)) j + F (Function.update v l 0) j =
      F (Function.update v l p) j + F (Function.update v l q) j := by
  by_cases hl : l ∈ φ.fibre j
  swap
  · have indep : ∀ r r' : grp (A.c l),
        F (Function.update v l r) j = F (Function.update v l r') j := by
      intro r r'
      refine (hF j).1 _ _ fun i hi => ?_
      have hil : i ≠ l := fun e => hl (e ▸ hi)
      rw [Function.update_of_ne hil, Function.update_of_ne hil]
    rw [indep (p + q) p, indep 0 q]
  · have at_zero : F (Function.update v l 0) j = 0 := by
      have double := (hF j).2 v l hl 0 0
      rw [add_zero] at double
      exact left_eq_add.1 double
    rw [at_zero, add_zero, (hF j).2 v l hl p q]

/-- Suppose `f` lies over a map whose fibres are single points, and `ρ` is a fibrewise-linear
inverse to it on coordinates. Then `f` is strongly coCartesian over `LM^⊗`. -/
private theorem isStrongCocart_of_section {X Y : OpObj grp}
    (f : X ⟶ Y) (hpt : ∀ k, ∃ l, (OpHom.α f).toAss.fibre k = [l])
    (ρ : Elt Y → Elt X)
    (hloc : ∀ l k, l ∈ (OpHom.α f).toAss.fibre k →
      ∀ y y' : Elt Y, y k = y' k → ρ y l = ρ y' l)
    (hlin : ∀ l k, l ∈ (OpHom.α f).toAss.fibre k → ∀ (y : Elt Y) (a b : grp (Y.c k)),
      ρ (Function.update y k (a + b)) l =
        ρ (Function.update y k a) l + ρ (Function.update y k b) l)
    (hleft : ∀ (s : Elt X) l k, l ∈ (OpHom.α f).toAss.fibre k → ρ (OpHom.Φ f s) l = s l)
    (hinv : ∀ y, OpHom.Φ f (ρ y) = y) :
    IsStrongCocart (opπ grp) f := by
  intro Z g β hβ
  have base : OpHom.α f ≫ β = OpHom.α g := hβ
  have hg : IsFibMultilinear (LM.Hom.toAss (OpHom.α f ≫ β)) (OpHom.Φ g) := base ▸ OpHom.mult g
  have mem_comp : ∀ k l, l ∈ (LM.Hom.toAss (OpHom.α f ≫ β)).fibre k ↔
      ∃ j ∈ β.toAss.fibre k, l ∈ (OpHom.α f).toAss.fibre j := fun _ _ => List.mem_flatMap
  -- The only possible factorisation on coordinates is `Φ g ∘ ρ`.
  have hmult : IsFibMultilinear β.toAss (OpHom.Φ g ∘ ρ) := by
    intro k
    constructor
    · intro y y' agree
      refine (hg k).1 _ _ fun l hl => ?_
      obtain ⟨j, hj, hlj⟩ := (mem_comp k l).1 hl
      exact hloc l j hlj y y' (agree j hj)
    · intro y j hj a b
      obtain ⟨l₀, hl₀⟩ := hpt j
      have mem₀ : l₀ ∈ (OpHom.α f).toAss.fibre j := by
        rw [hl₀]
        exact List.mem_singleton_self _
      have only_l₀ : ∀ r, OpHom.Φ g (ρ (Function.update y j r)) k =
          OpHom.Φ g (Function.update (ρ y) l₀ (ρ (Function.update y j r) l₀)) k := by
        intro r
        refine (hg k).1 _ _ fun l hl => ?_
        rcases eq_or_ne l l₀ with rfl | hne
        · simp only [Function.update_self]
        · rw [Function.update_of_ne hne]
          obtain ⟨i, -, hli⟩ := (mem_comp k l).1 hl
          have hij : i ≠ j := by
            intro e
            subst e
            rw [hl₀, List.mem_singleton] at hli
            exact hne hli
          exact hloc l i hli _ _ (Function.update_of_ne hij _ _)
      simp only [Function.comp_apply]
      rw [only_l₀ (a + b), only_l₀ a, only_l₀ b, hlin l₀ j mem₀ y a b,
        (hg k).2 _ l₀ ((mem_comp k l₀).2 ⟨j, hj, mem₀⟩)]
  refine ⟨⟨β, OpHom.Φ g ∘ ρ, hmult⟩, ⟨opHom_ext base (funext fun s => funext fun k => ?_), rfl⟩,
    fun v ⟨hv, hvβ⟩ => opHom_ext hvβ (funext fun y => ?_)⟩
  · refine (hg k).1 _ _ fun l hl => ?_
    obtain ⟨j, -, hlj⟩ := (mem_comp k l).1 hl
    exact hleft s l j hlj
  · have at_ρ := congrArg (fun w => OpHom.Φ w (ρ y)) hv
    change OpHom.Φ v (OpHom.Φ f (ρ y)) = _ at at_ρ
    rw [hinv] at at_ρ
    exact at_ρ

/-- For a map to a single colour whose fibre is one point, being strongly coCartesian over `LM^⊗`
implies being strongly coCartesian over `Fin∗`. -/
private theorem isStrongCocart_fin {X : OpObj grp}
    {c : LM.Color} {d : Fin 1 → Lab} (f : X ⟶ (⟨LM.ofColor c, d⟩ : OpObj grp))
    (l₀ : Fin X.x.n) (hl₀ : (OpHom.α f).toAss.fibre (0 : Fin 1) = [l₀])
    (hf : IsStrongCocart (opπ grp) f) :
    IsStrongCocart (opπ grp ⋙ LM.toAss ⋙ Ass.toFinPointed) f := by
  intro W g γ hγ
  revert hγ
  change FinPointed.of 1 ⟶ FinPointed.of W.x.n at γ
  intro hγ
  have base : (OpHom.α f).toAss.toFinPointed ≫ γ = (OpHom.α g).toAss.toFinPointed := hγ
  have fibre_g := fibre_of_comp (OpHom.α f).toAss l₀ hl₀ (OpHom.α g).toAss γ base
  have colour := col_of_fibre (OpHom.α f) l₀ hl₀
  have fibre_γ : ∀ j : Fin W.x.n, (assOfOne γ).fibre j =
      if γ.hom.toFun (some 0) = some j then [0] else [] := fun _ => rfl
  -- Lift `γ` to a map of `LM^⊗`, with its colouring inherited from `g`.
  let B : LM.ofColor c ⟶ W.x := ⟨assOfOne γ, fun j => by
    obtain ⟨r, hr⟩ := (OpHom.α g).coloring j
    refine ⟨r, Eq.trans ?_ hr⟩
    change ((assOfOne γ).fibre j).map (fun _ => c) = ((OpHom.α g).toAss.fibre j).map X.x.col
    rw [fibre_γ, fibre_g]
    split_ifs <;> simp only [Fin.isValue, List.map_cons, List.map_nil, colour]⟩
  have factor : OpHom.α f ≫ B = OpHom.α g := by
    refine LM.Hom.ext (assHom_ext_fibre (funext fun j => ?_))
    change ((assOfOne γ).fibre j).flatMap (OpHom.α f).toAss.fibre = (OpHom.α g).toAss.fibre j
    rw [fibre_γ, fibre_g]
    split_ifs
    · change (OpHom.α f).toAss.fibre (0 : Fin 1) ++ [] = [l₀]
      rw [List.append_nil, hl₀]
    · rfl
  obtain ⟨v, ⟨hv, hvB⟩, huniq⟩ := hf g B factor
  refine ⟨v, ⟨hv, ?_⟩, fun w ⟨hw, hwγ⟩ => huniq w ⟨hw, ?_⟩⟩
  · change (OpHom.α v).toAss.toFinPointed = γ
    rw [show OpHom.α v = B from hvB]
    rfl
  · change OpHom.α w = B
    refine LM.Hom.ext ?_
    change (OpHom.α w).toAss = assOfOne γ
    rw [eq_assOfOne (OpHom.α w).toAss]
    congr 1

end Operators

section Ring

variable (R : Type) [Ring R] (M₀ : Type) [AddCommGroup M₀]

/-- Labels for the ring model: one each for the ring `R`, the module `R ⊗ M₀` and the group of
generators `M₀`. -/
inductive FreeLbl
  | ringL
  | tensorL
  | genL

/-- The abelian group named by a label: `R`, `R ⊗ M₀` or `M₀`. -/
def grpF (lbl : FreeLbl) :
    AddCommGrpCat.{0} :=
  match lbl with
  | .ringL => AddCommGrpCat.of R
  | .tensorL =>
      AddCommGrpCat.of (R ⊗[ℤ] M₀)
  | .genL => AddCommGrpCat.of M₀

/-- How the module section labels colours: `a` by `R`, and `m` by `R ⊗ M₀`. -/
def colLbl (col : LM.Color) :
    FreeLbl :=
  match col with
  | .a => .ringL
  | .m => .tensorL

/-- Projection of the group of a colour to `R`, which is zero at `m`. -/
def toRc (col : LM.Color) :
    grpF R M₀ (colLbl col) →+ R :=
  match col with
  | .a => AddMonoidHom.id R
  | .m => 0

/-- Projection of the group of a colour to `R ⊗ M₀`, which is zero at `a`. -/
def toNc (col : LM.Color) :
    grpF R M₀ (colLbl col) →+ R ⊗[ℤ] M₀ :=
  match col with
  | .a => 0
  | .m => AddMonoidHom.id _

/-- The map from `R` to the group of a colour, which is zero at `m`. -/
def ofRc (col : LM.Color) :
    R →+ grpF R M₀ (colLbl col) :=
  match col with
  | .a => AddMonoidHom.id R
  | .m => 0

/-- The map from `R ⊗ M₀` to the group of a colour, which is zero at `a`. -/
def ofNc (col : LM.Color) :
    R ⊗[ℤ] M₀ →+ grpF R M₀ (colLbl col) :=
  match col with
  | .a => 0
  | .m => AddMonoidHom.id _

variable {R M₀}

/-- The `R`-part and the `R ⊗ M₀`-part of an element add up to it. -/
private theorem ofRc_toRc_add (col : LM.Color) (z : grpF R M₀ (colLbl col)) :
    ofRc R M₀ col (toRc R M₀ col z) + ofNc R M₀ col (toNc R M₀ col z) = z := by
  rcases col with _ | _ <;>
    simp only [toRc, toNc, ofRc, ofNc, AddMonoidHom.zero_apply, zero_add, add_zero] <;> rfl

/-- At the colour `a`, projecting `ofRc r + ofNc t` to `R` returns `r`. -/
private theorem toRc_ofRc_add (col : LM.Color) (hcol : col = .a)
    (r : R) (t : R ⊗[ℤ] M₀) :
    toRc R M₀ col (ofRc R M₀ col r + ofNc R M₀ col t) = r := by
  subst hcol
  simp only [toRc, ofRc, ofNc, AddMonoidHom.zero_apply, add_zero] <;> rfl

/-- At the colour `m`, projecting `ofRc r + ofNc t` to `R ⊗ M₀` returns `t`. -/
private theorem toNc_ofRc_add (col : LM.Color) (hcol : col = .m)
    (r : R) (t : R ⊗[ℤ] M₀) :
    toNc R M₀ col (ofRc R M₀ col r + ofNc R M₀ col t) = t := by
  subst hcol
  simp only [toNc, ofRc, AddMonoidHom.zero_apply, ofNc, zero_add] <;> rfl

/-- The value of `ofRc r + ofNc t` depends on `r` alone at `a`, and on `t` alone at `m`. -/
private theorem ofRc_add_congr (col : LM.Color) {r₁ r₂ : R} {t₁ t₂ : R ⊗[ℤ] M₀}
    (onA : col = .a → r₁ = r₂) (onM : col = .m → t₁ = t₂) :
    ofRc R M₀ col r₁ + ofNc R M₀ col t₁ = ofRc R M₀ col r₂ + ofNc R M₀ col t₂ := by
  cases col with
  | a =>
    obtain rfl := onA rfl
    simp only [AddMonoidHom.zero_apply, add_zero, ofNc]
  | m =>
    obtain rfl := onM rfl
    simp only [AddMonoidHom.zero_apply, zero_add, ofRc]

/-- The comparison map from the group of one colour to that of another; for equal colours it is
the identity. -/
def recolor (src tgt : LM.Color) :
    grpF R M₀ (colLbl src) →+ grpF R M₀ (colLbl tgt) :=
  (ofRc R M₀ tgt).comp (toRc R M₀ src) +
    (ofNc R M₀ tgt).comp (toNc R M₀ src)

/-- For equal colours, recolouring and then recolouring back changes nothing. -/
private theorem recolor_recolor (src tgt : LM.Color) (same : src = tgt)
    (z : grpF R M₀ (colLbl src)) :
    recolor tgt src (recolor src tgt z) = z := by
  have trivially : ∀ (col : LM.Color) (w : grpF R M₀ (colLbl col)), recolor col col w = w :=
    fun col w => ofRc_toRc_add col w
  subst same
  exact (trivially _ _).trans (trivially _ _)

/-- The ordered product in `R` of the entries `coef i`, for `i` running through the list `word`. -/
def prodL {ι : Type} (coef : ι → R) (word : List ι) : R :=
  (word.map coef).prod

/-- For `word = [i₁, …, i_k]`, the element `coef i₁ ⋯ coef i_{k-1} • vec i_k`; the empty list
gives `0`. -/
def actL {ι : Type} (coef : ι → R) (vec : ι → R ⊗[ℤ] M₀) (word : List ι) :
    R ⊗[ℤ] M₀ :=
  match word with
  | [] => 0
  | [i₀] => vec i₀
  | i₀ :: i₁ :: tl => coef i₀ • actL coef vec (i₁ :: tl)

variable {ι : Type}

/-- The head of a list with non-empty tail acts by scalar multiplication in `actL`. -/
private theorem actL_cons {coef : ι → R} {vec : ι → R ⊗[ℤ] M₀}
    (hd : ι) {tl : List ι} (htl : tl ≠ []) :
    actL coef vec (hd :: tl) = coef hd • actL coef vec tl := by
  obtain ⟨_, _, rfl⟩ := List.exists_cons_of_ne_nil htl
  rfl

/-- On a list ending in `last`, `actL` is the product of the earlier entries acting on
`vec last`. -/
private theorem actL_append_singleton (coef : ι → R) (vec : ι → R ⊗[ℤ] M₀)
    (last : ι) (word : List ι) :
    actL coef vec (word ++ [last]) = prodL coef word • vec last := by
  induction word with
  | nil => simp [actL, prodL]
  | cons hd tl step =>
    rw [List.cons_append, actL_cons hd (by simp : tl ++ [last] ≠ []), step]
    simp only [prodL, List.map_cons, List.prod_cons, mul_smul]

/-- Families agreeing on the members of a list have the same `prodL` and `actL` along
it. -/
private theorem prodL_actL_congr
    {r r' : ι → R} {n n' : ι → R ⊗[ℤ] M₀} (word : List ι)
    (agree : ∀ i ∈ word, r i = r' i ∧ n i = n' i) :
    prodL r word = prodL r' word ∧ actL r n word = actL r' n' word := by
  induction word with
  | nil => exact ⟨rfl, rfl⟩
  | cons hd tl step =>
    obtain ⟨eqR, eqN⟩ := agree hd (by simp)
    obtain ⟨eqP, eqA⟩ := step fun i hi => agree i (List.mem_cons_of_mem hd hi)
    constructor
    · simp only [prodL, List.map_cons, List.prod_cons] at eqP ⊢
      rw [eqR, eqP]
    · rcases eq_or_ne tl [] with rfl | htl
      · exact eqN
      · rw [actL_cons hd htl, actL_cons hd htl, eqR, eqA]

variable [DecidableEq ι]

/-- Along a list without repetitions, `prodL` and `actL` are additive in the entry at any
member of the list. -/
private theorem prodL_actL_add (coef : ι → R) (vec : ι → R ⊗[ℤ] M₀)
    (i : ι) (p q : R) (v w : R ⊗[ℤ] M₀) (word : List ι)
    (distinct : word.Nodup) (hi : i ∈ word) :
    prodL (Function.update coef i (p + q)) word =
        prodL (Function.update coef i p) word + prodL (Function.update coef i q) word ∧
      actL (Function.update coef i (p + q)) (Function.update vec i (v + w)) word =
        actL (Function.update coef i p) (Function.update vec i v) word +
          actL (Function.update coef i q) (Function.update vec i w) word := by
  induction word with
  | nil => simp at hi
  | cons hd tl step =>
    rw [List.nodup_cons] at distinct
    have headP : ∀ c : ι → R, prodL c (hd :: tl) = c hd * prodL c tl := fun _ => rfl
    have headA (htl : tl ≠ []) (c : ι → R) (u : ι → R ⊗[ℤ] M₀) :
        actL c u (hd :: tl) = c hd • actL c u tl := actL_cons hd htl
    by_cases here : i = hd
    · subst here
      -- `i` does not recur in the tail, so only the head feels the update
      have away : ∀ (a : R) (b : R ⊗[ℤ] M₀),
          prodL (Function.update coef i a) tl = prodL coef tl ∧
            actL (Function.update coef i a) (Function.update vec i b) tl =
              actL coef vec tl := by
        intro a b
        refine prodL_actL_congr tl fun j hj => ?_
        have hji : j ≠ i := ne_of_mem_of_not_mem hj distinct.1
        exact ⟨Function.update_of_ne hji _ _, Function.update_of_ne hji _ _⟩
      have awayP : ∀ a : R, prodL (Function.update coef i a) tl = prodL coef tl :=
        fun a => (away a 0).1
      have awayA : ∀ (a : R) (b : R ⊗[ℤ] M₀),
          actL (Function.update coef i a) (Function.update vec i b) tl = actL coef vec tl :=
        fun a b => (away a b).2
      constructor
      · simp only [headP, awayP, Function.update_self, add_mul]
      · rcases eq_or_ne tl [] with rfl | htl
        · simp only [actL, Function.update_self]
        · simp only [headA htl, awayA, Function.update_self, add_smul]
    · have hmem : i ∈ tl := (List.mem_cons.1 hi).resolve_left here
      have other : hd ≠ i := fun e => here e.symm
      obtain ⟨stepP, stepA⟩ := step distinct.2 hmem
      constructor
      · simp only [headP, Function.update_of_ne other, stepP, mul_add]
      · simp only [headA (List.ne_nil_of_mem hmem), Function.update_of_ne other, stepA, smul_add]

end Ring

section Section

variable {R : Type} [Ring R] {M₀ : Type} [AddCommGroup M₀]

variable (R M₀) in
/-- The value of the module section at an object of `LM^⊗`: each `a`-point is labelled by `R` and
each `m`-point by `R ⊗ M₀`. -/
def secObj (X : LM) :
    OpObj (grpF R M₀) :=
  ⟨X, fun l => colLbl (X.col l)⟩

/-- The family of `R`-components of an element over `x`. -/
def rOf {x : LM} (s : Elt (secObj R M₀ x))
    (l : Fin x.n) : R :=
  toRc R M₀ (x.col l) (s l)

/-- The family of `R ⊗ M₀`-components of an element over `x`. -/
def nOf {x : LM} (s : Elt (secObj R M₀ x))
    (l : Fin x.n) : R ⊗[ℤ] M₀ :=
  toNc R M₀ (x.col l) (s l)

/-- The map of elements which the module section assigns to `f`. At an `a`-point it multiplies the
fibre in `R`; at an `m`-point it forms `r₁ ⋯ r_k • n`, using the action on `R ⊗ M₀`. -/
def evalΦ {x y : LM} (f : x ⟶ y)
    (s : Elt (secObj R M₀ x)) : Elt (secObj R M₀ y) :=
  fun k =>
    ofRc R M₀ (y.col k) (prodL (rOf s) (f.toAss.fibre k)) +
      ofNc R M₀ (y.col k) (actL (rOf s) (nOf s) (f.toAss.fibre k))

/-- The map `evalΦ f` is multilinear on every fibre of `f`. -/
private theorem evalΦ_mult {X Y : LM} (f : X ⟶ Y) :
    IsFibMultilinear (X := secObj R M₀ X) (Y := secObj R M₀ Y)
      f.toAss (evalΦ f) := by
  refine fun k => ⟨fun s t agree => ?_, fun s l hl p q => ?_⟩
  · have same := prodL_actL_congr (r := rOf s) (r' := rOf t) (n := nOf s) (n' := nOf t)
      (f.toAss.fibre k) fun i hi => by simp only [rOf, nOf, agree i hi, and_self]
    unfold evalΦ
    rw [same.1, same.2]
  · have updR : ∀ z, rOf (Function.update s l z) =
        Function.update (rOf s) l (toRc R M₀ (X.col l) z) := by
      intro z
      refine funext fun i => ?_
      exact Function.apply_update (fun i => ⇑(toRc R M₀ (X.col i))) s l z i
    have updN : ∀ z, nOf (Function.update s l z) =
        Function.update (nOf s) l (toNc R M₀ (X.col l) z) := by
      intro z
      refine funext fun i => ?_
      exact Function.apply_update (fun i => ⇑(toNc R M₀ (X.col i))) s l z i
    have sumR : (toRc R M₀ (X.col l)) (p + q) =
        toRc R M₀ (X.col l) p + toRc R M₀ (X.col l) q := map_add _ p q
    have sumN : (toNc R M₀ (X.col l)) (p + q) =
        toNc R M₀ (X.col l) p + toNc R M₀ (X.col l) q := map_add _ p q
    obtain ⟨addP, addA⟩ := prodL_actL_add (rOf s) (nOf s) l
      (toRc R M₀ (X.col l) p) (toRc R M₀ (X.col l) q)
      (toNc R M₀ (X.col l) p) (toNc R M₀ (X.col l) q) _ (f.toAss.nodup k) hl
    unfold evalΦ
    rw [updR, updR, updR, updN, updN, updN, sumR, sumN, addP, addA, map_add, map_add]
    abel

/-- An identity map of `LM^⊗` acts on elements as the identity. -/
private theorem evalΦ_id (X : LM) (s : Elt (secObj R M₀ X)) :
    evalΦ (𝟙 X) s = s := by
  refine funext fun l => ?_
  refine Eq.trans ?_ (ofRc_toRc_add (X.col l) (s l))
  have oneP : prodL (rOf s) [l] = rOf s l := mul_one _
  have oneA : actL (rOf s) (nOf s) [l] = nOf s l := rfl
  exact congrArg₂ (fun r t => ofRc R M₀ (X.col l) r + ofNc R M₀ (X.col l) t) oneP oneA

/-- A fibre over an `a`-point is coloured `a ⋯ a`, and one over an `m`-point is coloured
`a ⋯ a m`. -/
private theorem colors_of_coloring {X : LM} {word : List (Fin X.n)} {col : LM.Color}
    (hword : LM.IsColoring X.col col word) :
    (col = .a → ∀ i ∈ word, X.col i = .a) ∧
      (col = .m → ∃ init last, word = init ++ [last] ∧
        (∀ i ∈ init, X.col i = .a) ∧ X.col last = .m) := by
  obtain ⟨N, hN⟩ := hword
  have allA : ∀ L : List (Fin X.n), L.map X.col = List.replicate N LM.Color.a →
      ∀ i ∈ L, X.col i = LM.Color.a := by
    intro L hL i hi
    have hcol : X.col i ∈ L.map X.col := List.mem_map_of_mem hi
    rw [hL] at hcol
    exact List.eq_of_mem_replicate hcol
  constructor
  · rintro rfl
    simp only [List.append_nil, reduceCtorEq, if_false] at hN
    exact allA word hN
  · rintro rfl
    simp only [if_true] at hN
    obtain ⟨init, final, rfl, hinit, hfinal⟩ := List.map_eq_append_iff.1 hN
    obtain ⟨last, rfl, hlast⟩ := List.map_eq_singleton_iff.1 hfinal
    exact ⟨init, last, rfl, allA init hinit, hlast⟩

/-- The product along a concatenation of lists is the product of their products. -/
private theorem prodL_flatMap {I J : Type} (coef : I → R) (block : J → List I)
    (word : List J) :
    prodL coef (word.flatMap block) = prodL (fun j => prodL coef (block j)) word := by
  induction word with
  | nil => rfl
  | cons hd tl step =>
    simp only [prodL, List.flatMap_cons, List.map_append, List.prod_append,
      List.map_cons, List.prod_cons] at step ⊢
    rw [step]

/-- `evalΦ` respects composition, because `R` is associative and acts associatively on
`R ⊗ M₀`. -/
private theorem evalΦ_comp {X Y Z : LM} (f : X ⟶ Y) (g : Y ⟶ Z)
    (s : Elt (secObj R M₀ X)) :
    evalΦ (f ≫ g) s = evalΦ g (evalΦ f s) := by
  refine funext fun k => ?_
  obtain ⟨allA, endsM⟩ := colors_of_coloring (g.coloring k)
  have blocks : (LM.Hom.toAss (f ≫ g)).fibre k =
      (g.toAss.fibre k).flatMap f.toAss.fibre := rfl
  -- reading off the components of `evalΦ f s` at points of the matching colour
  have readR : ∀ j, Y.col j = .a →
      rOf (evalΦ f s) j = prodL (rOf s) (f.toAss.fibre j) :=
    fun _ hj => toRc_ofRc_add _ hj _ _
  have readN : ∀ j, Y.col j = .m →
      nOf (evalΦ f s) j = actL (rOf s) (nOf s) (f.toAss.fibre j) :=
    fun _ hj => toNc_ofRc_add _ hj _ _
  have coefA : ∀ word : List (Fin Y.n), (∀ j ∈ word, Y.col j = .a) →
      prodL (rOf s) (word.flatMap f.toAss.fibre) = prodL (rOf (evalΦ f s)) word := by
    intro word hword
    have hmap : word.map (fun j => prodL (rOf s) (f.toAss.fibre j)) =
        word.map (rOf (evalΦ f s)) :=
      List.map_congr_left fun j hj => (readR j (hword j hj)).symm
    rw [prodL_flatMap]
    exact congrArg List.prod hmap
  have partR (hk : Z.col k = .a) :
      prodL (rOf s) ((LM.Hom.toAss (f ≫ g)).fibre k) =
        prodL (rOf (evalΦ f s)) (g.toAss.fibre k) := by
    rw [blocks]
    exact coefA _ (allA hk)
  have partN (hk : Z.col k = .m) :
      actL (rOf s) (nOf s) ((LM.Hom.toAss (f ≫ g)).fibre k) =
        actL (rOf (evalΦ f s)) (nOf (evalΦ f s)) (g.toAss.fibre k) := by
    obtain ⟨init, last, hg, hinit, hlast⟩ := endsM hk
    obtain ⟨pre, pt, hf, -⟩ := (colors_of_coloring (f.coloring last)).2 hlast
    have hsplit : (LM.Hom.toAss (f ≫ g)).fibre k =
        (init.flatMap f.toAss.fibre ++ pre) ++ [pt] := by
      rw [blocks, hg, List.flatMap_append, List.append_assoc, ← hf, List.flatMap_singleton]
    have lastN : nOf (evalΦ f s) last = prodL (rOf s) pre • nOf s pt := by
      rw [readN last hlast, hf, actL_append_singleton]
    rw [hsplit, hg, actL_append_singleton, actL_append_singleton, lastN,
      ← coefA init hinit, smul_smul]
    simp only [prodL, List.map_append, List.prod_append]
  exact ofRc_add_congr (Z.col k) partR partN

variable (R M₀) in
/-- The section `LM^⊗ → O^⊗` given by the algebra `R` together with its left module `R ⊗ M₀`. -/
def secR :
    LM ⥤ OpObj (grpF R M₀) where
  obj X := secObj R M₀ X
  map f := ⟨f, evalΦ f, evalΦ_mult f⟩
  map_id X :=
    opHom_ext rfl <| funext <| evalΦ_id X
  map_comp f g :=
    opHom_ext rfl <| funext <| evalΦ_comp f g

/-- Every fibre of an inert map of `LM^⊗` consists of a single point. -/
private theorem fibre_singleton_of_inert {X Y : LM} (f : X ⟶ Y)
    (hinert : FinPointed.inert f.toAss.toFinPointed) (k : Fin Y.n) :
    ∃ l, f.toAss.fibre k = [l] := by
  obtain ⟨pt, hpt, uniq⟩ := hinert k
  rcases pt with _ | l
  · have bad := f.toAss.toFinPointed.hom.map_point.symm.trans hpt
    simp only [reduceCtorEq] at bad
  · have collapse := list_eq (f.toAss.nodup k) l True fun i => by
      rw [f.toAss.mem_fibre]
      exact ⟨fun hi => ⟨Option.some_injective _ (uniq _ hi), trivial⟩, fun h => h.1 ▸ hpt⟩
    exact ⟨l, collapse.trans (if_pos trivial)⟩

/-- The only point of a one-point fibre has the colour of its image. -/
private theorem col_eq_of_fibre {X Y : LM} (f : X ⟶ Y) {l : Fin X.n} {k : Fin Y.n}
    (hfib : f.toAss.fibre k = [l]) :
    X.col l = Y.col k := by
  obtain ⟨allA, endsM⟩ := colors_of_coloring (f.coloring k)
  generalize hk : Y.col k = col
  cases col with
  | a =>
    refine allA hk l ?_
    rw [hfib]
    exact List.mem_singleton_self l
  | m =>
    obtain ⟨init, last, hword, -, hlast⟩ := endsM hk
    have hmem : last ∈ [l] := by
      rw [← hfib, hword]
      exact List.mem_append_right init (List.mem_singleton_self last)
    obtain rfl := List.mem_singleton.1 hmem
    exact hlast

/-- At a point with one-point fibre, `evalΦ` merely recolours the coordinate. -/
private theorem evalΦ_singleton {X Y : LM} (f : X ⟶ Y) (s : Elt (secObj R M₀ X))
    {l : Fin X.n} {k : Fin Y.n} (hfib : f.toAss.fibre k = [l]) :
    evalΦ f s k = recolor (X.col l) (Y.col k) (s l) := by
  have oneP : prodL (rOf s) [l] = rOf s l := mul_one _
  have oneA : actL (rOf s) (nOf s) [l] = nOf s l := rfl
  unfold evalΦ
  rw [hfib, oneP, oneA]
  rfl

/-- For inert `f`, the map `t ↦ (l ↦ t_{f(l)})` splitting `secR.map f`, with value `0` at
the points sent to the base point. -/
private def inertSection {X Y : LM} (f : X ⟶ Y)
    (t : Elt (secObj R M₀ Y)) : Elt (secObj R M₀ X) :=
  fun l =>
    match f.toAss.toFinPointed.hom.toFun (some l) with
    | some k => recolor (Y.col k) (X.col l) (t k)
    | none => 0

/-- At a point lying over `k`, `inertSection` is the recoloured `k`-th coordinate. -/
private theorem inertSection_eq {X Y : LM} (f : X ⟶ Y) (t : Elt (secObj R M₀ Y))
    {l : Fin X.n} {k : Fin Y.n} (hl : l ∈ f.toAss.fibre k) :
    inertSection f t l = recolor (Y.col k) (X.col l) (t k) := by
  have image := (f.toAss.mem_fibre l k).1 hl
  simp only [inertSection, image]
  rfl

/-- The module section sends an inert map of `LM^⊗` to a strongly coCartesian map of `O^⊗`. -/
private theorem isStrongCocart_secR {X Y : LM} (φ : X ⟶ Y)
    (hinert : FinPointed.inert φ.toAss.toFinPointed) :
    IsStrongCocart (opπ (grpF R M₀)) ((secR R M₀).map φ) := by
  refine isStrongCocart_of_section _
    (fibre_singleton_of_inert φ hinert) (inertSection φ) ?_ ?_ ?_ ?_
  · intro l k hl s t agree
    rw [inertSection_eq φ s hl, inertSection_eq φ t hl, agree]
  · intro l k hl t p q
    have value (z : Elt (secObj R M₀ Y)) := inertSection_eq φ z hl
    rw [value, value, value]
    simp only [Function.update_self]
    exact map_add _ p q
  · intro s l k hl
    obtain ⟨l', hfib⟩ := fibre_singleton_of_inert φ hinert k
    obtain rfl : l = l' := by
      have hin : l ∈ φ.toAss.fibre k := hl
      rw [hfib] at hin
      exact List.mem_singleton.1 hin
    rw [inertSection_eq φ _ hl]
    change recolor _ _ (evalΦ φ s k) = s l
    rw [evalΦ_singleton φ s hfib]
    exact recolor_recolor _ _ (col_eq_of_fibre φ hfib) _
  · intro t
    funext k
    obtain ⟨l, hfib⟩ := fibre_singleton_of_inert φ hinert k
    have hl : l ∈ φ.toAss.fibre k := by
      rw [hfib]
      exact List.mem_singleton_self l
    change evalΦ φ (inertSection φ t) k = t k
    rw [evalΦ_singleton φ _ hfib, inertSection_eq φ t hl]
    exact recolor_recolor _ _ (col_eq_of_fibre φ hfib).symm _

variable (R M₀) in
/-- The structure map `q : N(O^⊗) → LM^⊗` of the LM-operad whose colours are the groups `R`,
`R ⊗ M₀` and `M₀`. -/
def qR :
    nerve (OpObj (grpF R M₀)) ⟶ lmNerve.{0} :=
  nerveMap (opπ (grpF R M₀)) ≫ up (nerve LM)

variable (R M₀) in
/-- The map of nerves induced by the module section `secR`. -/
def sR :
    lmNerve.{0} ⟶ nerve (OpObj (grpF R M₀)) :=
  down (nerve LM) ≫ nerveMap (secR R M₀)

/-- `qR` after `sR` is the identity. -/
private theorem sR_qR :
    sR R M₀ ≫ qR R M₀ = 𝟙 _ :=
  rfl

/-- The value of `sR` on the edge given by `φ`. -/
private theorem sR_lmEdge {X Y : LM} (φ : X ⟶ Y) :
    (sR R M₀).app _ (lmEdge φ) =
      ComposableArrows.mk₁ ((secR R M₀).map φ) := by
  refine Eq.trans ?_ (nerveMap_app_mk₁ (secR R M₀) φ)
  rfl

/-- The value of `qR` on the edge given by `ψ`. -/
private theorem qR_mk₁ {S T : OpObj (grpF R M₀)} (ψ : S ⟶ T) :
    (qR R M₀).app (op ⦋1⦌) (ComposableArrows.mk₁ ψ) =
      lmEdge (OpHom.α ψ) :=
  ULift.ext _ _ (nerveMap_app_mk₁ (opπ (grpF R M₀)) ψ)

/-- The image under `sR` of an inert edge is coCartesian for `qR`. -/
private theorem isCocartesianEdge_sR (ε : lmNerve.{0} _⦋1⦌)
    (hε : FinPointed.inert (lmProj.app _ ε).down.hom) :
    IsCocartesianEdge (qR R M₀) ((sR R M₀).app _ ε) := by
  rcases ε with ⟨arrow⟩
  obtain ⟨X, Y, φ, rfl⟩ := ComposableArrows.mk₁_surjective arrow
  have strong : IsStrongCocart (opπ (grpF R M₀)) ((secR R M₀).map φ) :=
    isStrongCocart_secR φ hε
  rw [sR_lmEdge φ]
  exact isCocartesianEdge_comp_up _ _ (isCocartesianEdge_nerveMap _ _ strong)

/-- Restricting a left module to `Assoc^⊗` composes its section with the inclusion
`Assoc^⊗ ↪ LM^⊗` (the same statement appears in the `LeftModule` sanity file). -/
private theorem toHom_leftModuleRestriction' {E : SSet.{0}}
    (p : E ⟶ lmNerve.{0}) (w : (leftModuleObjects p : SSet.{0}) _⦋0⦌) :
    relativeFunctorSpace.toHom ((leftModuleRestriction p).app _ w) ≫
        pullback.fst p assToLM =
      assToLM ≫ relativeFunctorSpace.toHom w.1 := by
  have uncurryRes : ∀ {W : SSet.{0}} (k : W ⟶ (ihom lmNerve.{0}).obj E),
      uncurry (k ≫ (pre assToLM).app E) = assToLM ▷ W ≫ uncurry k := by
    intro W k
    rw [uncurry_natural_left, uncurry_pre]
    rw [← Category.assoc, whisker_exchange]
    rw [Category.assoc, ← uncurry_eq]
  have uncurryRes₃ : ∀ {U V W : SSet.{0}} (a : U ⟶ V) (b : V ⟶ W)
      (k : W ⟶ (ihom lmNerve.{0}).obj E),
      uncurry (a ≫ b ≫ k ≫ (pre assToLM).app E) =
        assToLM ▷ U ≫ uncurry (a ≫ b ≫ k) := by
    intro U V W a b k
    rw [← uncurryRes]
    simp only [Category.assoc]
  have hw : w.1 = (leftModuleObjects p).ι.app _ w := rfl
  rw [hw, relativeFunctorSpace.toHom, relativeFunctorSpace.toHom, homOfVertex, homOfVertex]
  simp only [Category.assoc, ← yonedaEquiv_symm_comp]
  rw [leftModuleRestriction, pullback.lift_fst]
  rw [uncurry_natural_left, uncurry_curry, Category.assoc, pullback.lift_fst]
  rw [← uncurry_natural_left, uncurryRes₃, ← Category.assoc]
  rw [lift_whiskerRight, ← Category.assoc assToLM, comp_lift]
  rw [Category.id_comp, Category.comp_id assToLM]
  congr 2

variable (R M₀) in
/-- The vertex of `LMod(M)`, for `qR`, given by `R ⊗ M₀` as a left module over its algebra `R`. -/
def moduleR :
    (leftModuleObjects (qR R M₀) : SSet.{0}) _⦋0⦌ :=
  ⟨vertexOfHom (sR R M₀) sR_qR, mem_largestWith_zero fun e he => by
    rw [toHom_vertexOfHom]
    exact ⟨he.1, isCocartesianEdge_comp' (qR R M₀) lmProj _
      (isCocartesianEdge_sR e he.1) he.2⟩⟩

variable (R M₀) in
/-- `R` as an associative algebra, obtained by restricting `moduleR` along `Assoc^⊗ ↪ LM^⊗`. -/
def algebraR :
    (assocAlgebras (lmAlgebraProj (qR R M₀)) : SSet.{0}) _⦋0⦌ :=
  ⟨(leftModuleRestriction (qR R M₀)).app _ (moduleR R M₀),
    mem_largestWith_zero fun e he => by
      have onFst : (pullback.fst (qR R M₀) assToLM).app _
          ((relativeFunctorSpace.toHom
            ((leftModuleRestriction (qR R M₀)).app _ (moduleR R M₀))).app _ e) =
          (sR R M₀).app _ (assToLM.app _ e) :=
        (congrArg (fun F => F.app _ e)
          (toHom_leftModuleRestriction' (qR R M₀) (moduleR R M₀))).trans
          (congrArg (fun F => F.app _ (assToLM.app _ e))
            (toHom_vertexOfHom (sR R M₀) sR_qR))
      have onBase : (lmAlgebraProj (qR R M₀)).app _
          ((relativeFunctorSpace.toHom
            ((leftModuleRestriction (qR R M₀)).app _ (moduleR R M₀))).app _ e) = e :=
        congrArg (fun F => F.app _ e)
          (toHom_comp''
            ((leftModuleRestriction (qR R M₀)).app _ (moduleR R M₀)))
      refine ⟨?_,
        isCocartesianEdge_comp' _ assProj _
          (isCocartesianEdge_pullback_snd
            (by rw [onFst]; exact isCocartesianEdge_sR _ he.1))
          (by rw [onBase]; exact he.2)⟩
      change FinPointed.inert
        (assProj.app _ ((lmAlgebraProj (qR R M₀)).app _ _)).down.hom
      rw [onBase]
      exact he.1⟩

variable (R M₀) in
/-- `R ⊗ M₀` as a vertex of `LMod_R(M)`, the left modules over the fixed algebra `R`. -/
def moduleOverR :
    (leftModuleObjectsOver (qR R M₀) (algebraR R M₀)) _⦋0⦌ :=
  pullbackVertex (moduleR R M₀)
    (stdSimplex.obj₀Equiv.symm 0) (const_app_zero' _ _).symm

/-- `moduleOverR` has `sR` as its underlying section. -/
private theorem leftModuleSection_moduleOverR : leftModuleSection (qR R M₀)
      (moduleOverR R M₀) = sR R M₀ := by
  rw [leftModuleSection]
  rw [moduleOverR]
  erw [pullbackVertex_fst]
  refine toHom_vertexOfHom (sR R M₀) sR_qR

end Section

section Oracle

variable {R : Type} [Ring R] {M₀ : Type} [AddCommGroup M₀]

variable (R M₀) in
/-- The object `(R, M₀)` of `O^⊗`, lying over `(a, m)`. -/
def pairObj : OpObj (grpF R M₀) :=
  ⟨LM.tuple 1, ![.ringL, .genL]⟩

/-- The map to a single colour which applies `ψ` to the coordinate at `l`, the only
point in the fibre of `β`. -/
def oneHom {S : OpObj (grpF R M₀)} {col : LM.Color} {lbl : FreeLbl}
    (β : S.x ⟶ LM.ofColor col) (l : Fin S.x.n)
    (hβ : β.toAss.fibre (0 : Fin 1) = [l])
    (ψ : grpF R M₀ (S.c l) →+ grpF R M₀ lbl) :
    S ⟶ (⟨LM.ofColor col, fun _ => lbl⟩ : OpObj (grpF R M₀)) :=
  ⟨β, fun s _ => ψ (s l), fun k => by
    obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) k 0
    refine ⟨fun s t agree => ?_, fun s i hi p q => ?_⟩
    · exact congrArg ψ (agree l (by rw [hβ]; exact List.mem_singleton_self _))
    · obtain rfl : i = l := by
        have hin : i ∈ β.toAss.fibre (0 : Fin 1) := hi
        rw [hβ] at hin
        exact List.eq_of_mem_singleton hin
      simp only [Function.update_self]
      exact map_add ψ p q⟩

/-- When `ψ` is the identity, `oneHom β l hβ ψ` is an inert edge over `β`. -/
private theorem isInertOverLM_oneHom {S : OpObj (grpF R M₀)}
    {col : LM.Color} (β : S.x ⟶ LM.ofColor col) (l : Fin S.x.n)
    (hβ : β.toAss.fibre (0 : Fin 1) = [l]) :
    IsInertOverLM (qR R M₀) β
      (ComposableArrows.mk₁ (oneHom β l hβ (AddMonoidHom.id _))) := by
  have onlyPt : ∀ i : Fin S.x.n, i ∈ β.toAss.fibre (0 : Fin 1) → i = l := by
    intro i hi
    rw [hβ] at hi
    exact List.eq_of_mem_singleton hi
  refine ⟨qR_mk₁ _, inert_of_fibre β.toAss l hβ, ?_⟩
  change IsCocartesianEdge
    (nerveMap (opπ (grpF R M₀) ⋙ LM.toAss ⋙ Ass.toFinPointed) ≫
      up (nerve FinPointed)) _
  refine isCocartesianEdge_comp_up _ _
    (isCocartesianEdge_nerveMap _ _ (isStrongCocart_fin _ l hβ ?_))
  refine isStrongCocart_of_section _ (fun k => ⟨l, ?_⟩)
    (fun t => Function.update 0 l (t (0 : Fin 1))) ?_ ?_ ?_ ?_
  · obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) k 0
    exact hβ
  · intro i k hi s t agree
    obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) k 0
    simp only [agree]
  · intro i k hi t p q
    obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) k 0
    obtain rfl : i = l := onlyPt i hi
    try simp only [Function.update_self]
    all_goals rfl
  · intro s i k hi
    obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) k 0
    obtain rfl : i = l := onlyPt i hi
    simp only [Function.update_self]
    rfl
  · intro t
    funext k
    obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) k 0
    change Function.update (0 : Elt S) l (t (0 : Fin 1)) l = _
    simp only [Function.update_self]

/-- The function `(r, x) ↦ (r, 1 ⊗ x)` on coordinates, underlying `gD`. -/
def gΦ (w : Elt (pairObj R M₀)) :
    Elt (secObj R M₀ (LM.tuple 1)) :=
  fun i =>
    match i with
    | ⟨0, _⟩ => (w (0 : Fin 2) : R)
    | ⟨1, _⟩ =>
      ((1 : R) ⊗ₜ[ℤ] (w (1 : Fin 2) : M₀) : R ⊗[ℤ] M₀)
    | ⟨n + 2, hn⟩ => absurd hn (by change ¬ n + 2 < 2; omega)

variable (R M₀) in
/-- The map `id ⊗ λ` from `(R, M₀)` to `(R, R ⊗ M₀)`, lying over the identity of `(a, m)`. -/
def gD :
    pairObj R M₀ ⟶ secObj R M₀ (LM.tuple 1) :=
  ⟨𝟙 _, gΦ, fun k => by
    have own : ∀ i, i ∈ (LM.Hom.toAss (𝟙 (LM.tuple 1))).fibre k ↔ i = k :=
      fun _ => List.mem_singleton
    refine ⟨fun s t agree => ?_, fun s i hi p q => ?_⟩
    · have atK := agree k ((own k).2 rfl)
      rcases k with ⟨_ | _ | n, hn⟩
      · exact atK
      · exact congrArg (fun z : M₀ => (1 : R) ⊗ₜ[ℤ] z) atK
      · exact absurd hn (by change ¬ n + 2 < 2; omega)
    · obtain rfl := (own i).1 hi
      rcases i with ⟨_ | _ | n, hn⟩
      · change Function.update s ⟨0, hn⟩ (p + q) ⟨0, hn⟩ =
          Function.update s ⟨0, hn⟩ p ⟨0, hn⟩ + Function.update s ⟨0, hn⟩ q ⟨0, hn⟩
        simp only [Function.update_self]
      · change (1 : R) ⊗ₜ[ℤ] (Function.update s ⟨1, hn⟩ (p + q) ⟨1, hn⟩ : M₀) =
          (1 : R) ⊗ₜ[ℤ] (Function.update s ⟨1, hn⟩ p ⟨1, hn⟩ : M₀) +
            (1 : R) ⊗ₜ[ℤ] (Function.update s ⟨1, hn⟩ q ⟨1, hn⟩ : M₀)
        simp only [Function.update_self]
        exact TensorProduct.tmul_add _ _ _
      · exact absurd hn (by change ¬ n + 2 < 2; omega)⟩

/-- Recolouring from a colour to itself changes nothing. -/
private theorem recolor_self (col : LM.Color) (z : grpF R M₀ (colLbl col)) :
    recolor col col z = z := by
  change ofRc R M₀ col (toRc R M₀ col z) + ofNc R M₀ col (toNc R M₀ col z) = z
  exact ofRc_toRc_add col z

variable (R M₀) in
/-- The first projection `(R, M₀) → R`, lying over `(a, m) → a`. -/
def paD :
    pairObj R M₀ ⟶ secObj R M₀ (LM.ofColor .a) :=
  oneHom (LM.inertA 0) (0 : Fin 2)
    rfl (AddMonoidHom.id _)

variable (R M₀) in
/-- The second projection `(R, M₀) → M₀`, lying over `(a, m) → m`. -/
def pmD :
    pairObj R M₀ ⟶
      (⟨LM.ofColor .m, fun _ => .genL⟩ : OpObj (grpF R M₀)) :=
  oneHom LM.inertM (1 : Fin 2)
    rfl (AddMonoidHom.id _)

variable (R M₀) in
/-- The unit map `λ : M₀ → R ⊗ M₀` with `λ(x) = 1 ⊗ x`, lying over the identity of `m`. -/
def lamD :
    (⟨LM.ofColor .m, fun _ => .genL⟩ : OpObj (grpF R M₀)) ⟶ secObj R M₀ (LM.ofColor .m) :=
  oneHom (𝟙 _) (0 : Fin 1) rfl
    (TensorProduct.mk ℤ R M₀ 1).toAddMonoidHom

variable (R M₀) in
/-- The bilinear map `(r, x) ↦ r ⊗ x` from `(R, M₀)` to `R ⊗ M₀`, lying over the action map
`(a, m) → m`. -/
def actD :
    pairObj R M₀ ⟶ secObj R M₀ (LM.ofColor .m) :=
  ⟨LM.act 1,
    fun s _ => ((s (0 : Fin 2) : R) ⊗ₜ[ℤ] (s (1 : Fin 2) : M₀) : R ⊗[ℤ] M₀),
    fun k => by
      obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) k 0
      have allIn : ∀ i, i ∈ (LM.act 1).toAss.fibre (0 : Fin 1) := by decide
      refine ⟨fun s t agree => ?_, fun s i hi p q => ?_⟩
      · change (s (0 : Fin 2) : R) ⊗ₜ[ℤ] (s (1 : Fin 2) : M₀) =
          (t (0 : Fin 2) : R) ⊗ₜ[ℤ] (t (1 : Fin 2) : M₀)
        rw [agree (0 : Fin 2) (allIn _), agree (1 : Fin 2) (allIn _)]
      · rcases i with ⟨_ | _ | n, hn⟩
        · change ((Function.update s ⟨0, hn⟩ (p + q) ⟨0, hn⟩ : R) ⊗ₜ[ℤ] (s (1 : Fin 2) : M₀)) =
            (Function.update s ⟨0, hn⟩ p ⟨0, hn⟩ : R) ⊗ₜ[ℤ] (s (1 : Fin 2) : M₀) +
              (Function.update s ⟨0, hn⟩ q ⟨0, hn⟩ : R) ⊗ₜ[ℤ] (s (1 : Fin 2) : M₀)
          simp only [Function.update_self]
          exact TensorProduct.add_tmul _ _ _
        · change ((s (0 : Fin 2) : R) ⊗ₜ[ℤ] (Function.update s ⟨1, hn⟩ (p + q) ⟨1, hn⟩ : M₀)) =
            (s (0 : Fin 2) : R) ⊗ₜ[ℤ] (Function.update s ⟨1, hn⟩ p ⟨1, hn⟩ : M₀) +
              (s (0 : Fin 2) : R) ⊗ₜ[ℤ] (Function.update s ⟨1, hn⟩ q ⟨1, hn⟩ : M₀)
          simp only [Function.update_self]
          exact TensorProduct.tmul_add _ _ _
        · exact absurd hn (by change ¬ n + 2 < 2; omega)⟩

/-- The coordinate vector of `pairObj` with entries `a` and `b`. -/
def pr (a : R) (b : M₀) :
    Elt (pairObj R M₀) :=
  Function.update
    (Function.update (0 : Elt (pairObj R M₀)) (0 : Fin 2) a) (1 : Fin 2) b

/-- A coordinate vector of `pairObj` is recovered by `pr` from its two entries. -/
private theorem pr_eta (w : Elt (pairObj R M₀)) :
    pr (R := R) (M₀ := M₀) (w (0 : Fin 2)) (w (1 : Fin 2)) = w := by
  funext i
  rcases i with ⟨_ | _ | n, hn⟩
  · rfl
  · rfl
  · exact absurd hn (by change ¬ n + 2 < 2; omega)

/-- Replacing the first entry of `pr a b` by `z` gives `pr z b`. -/
private theorem pr_update_zero (a b) (z : R) :
    Function.update (pr a b) (0 : Fin 2) z =
      pr (R := R) (M₀ := M₀) z b := by
  funext i
  rcases i with ⟨_ | _ | n, hn⟩
  · rfl
  · rfl
  · exact absurd hn (by change ¬ n + 2 < 2; omega)

/-- Replacing the second entry of `pr a b` by `z` gives `pr a z`. -/
private theorem pr_update_one (a b) (z : M₀) :
    Function.update (pr a b) (1 : Fin 2) z =
      pr (R := R) (M₀ := M₀) a z := by
  funext i
  rcases i with ⟨_ | _ | n, hn⟩
  · rfl
  · rfl
  · exact absurd hn (by change ¬ n + 2 < 2; omega)

/-- The multimorphism `(R, M₀) → R ⊗ M₀` is strongly coCartesian over `LM^⊗`. This is how the
universal property of `R ⊗ M₀` for biadditive maps appears in the operad. -/
private theorem isStrongCocart_actD :
    IsStrongCocart (opπ (grpF R M₀)) (actD R M₀) := by
  classical
  intro T f γ hγ
  revert hγ
  change LM.ofColor .m ⟶ T.x at γ
  intro hγ
  have over : LM.act 1 ≫ γ = OpHom.α f := hγ
  have fMul : IsFibMultilinear (LM.Hom.toAss (LM.act 1 ≫ γ)) (OpHom.Φ f) :=
    over ▸ OpHom.mult f
  have allIn : ∀ i, i ∈ (LM.act 1).toAss.fibre (0 : Fin 1) := by decide
  -- `γ` starts at a single point, so a fibre is either empty or that point.
  have dich : ∀ p : Fin T.x.n,
      γ.toAss.fibre p = [] ∨ γ.toAss.fibre p = [(0 : Fin 1)] := by
    intro p
    have key : γ.toAss.fibre p =
        if γ.toAss.toFinPointed.hom.toFun (some (0 : Fin 1)) = some p then
          [(0 : Fin 1)]
        else [] :=
      congrArg (fun a : Ass.Hom 1 T.x.n => a.fibre p)
        (eq_assOfOne γ.toAss)
    by_cases hit : γ.toAss.toFinPointed.hom.toFun (some (0 : Fin 1)) = some p
    · exact Or.inr (key.trans (if_pos hit))
    · exact Or.inl (key.trans (if_neg hit))
  have whole : ∀ p : Fin T.x.n, γ.toAss.fibre p = [(0 : Fin 1)] →
      ∀ i, i ∈ (LM.Hom.toAss (LM.act 1 ≫ γ)).fibre p := by
    intro p hp i
    exact List.mem_flatMap.2
      ⟨(0 : Fin 1), by rw [hp]; exact List.mem_singleton_self _, allIn i⟩
  -- An empty fibre makes `f` constant there.
  have constAt : ∀ p : Fin T.x.n, γ.toAss.fibre p = [] → ∀ (r : R) (m : M₀),
      OpHom.Φ f (pr r m) p = OpHom.Φ f (pr 0 0) p := by
    intro p hp r m
    refine (fMul p).1 _ _ fun i hi => ?_
    rcases List.mem_flatMap.1 hi with ⟨j, inFib, -⟩
    rw [hp] at inFib
    exact absurd inFib List.not_mem_nil
  -- A one-point fibre makes `f` additive in each variable.
  have addLeft : ∀ p : Fin T.x.n, γ.toAss.fibre p = [(0 : Fin 1)] → ∀ (r r' : R) (m : M₀),
      OpHom.Φ f (pr (r + r') m) p = OpHom.Φ f (pr r m) p + OpHom.Φ f (pr r' m) p := by
    intro p hp r r' m
    have eqn := (fMul p).2 (pr 0 m) (0 : Fin 2) (whole p hp _) r r'
    erw [pr_update_zero, pr_update_zero, pr_update_zero] at eqn
    exact eqn
  have addRight : ∀ p : Fin T.x.n, γ.toAss.fibre p = [(0 : Fin 1)] → ∀ (r : R) (m m' : M₀),
      OpHom.Φ f (pr r (m + m')) p = OpHom.Φ f (pr r m) p + OpHom.Φ f (pr r m') p := by
    intro p hp r m m'
    have eqn := (fMul p).2 (pr r 0) (1 : Fin 2) (whole p hp _) m m'
    erw [pr_update_one, pr_update_one, pr_update_one] at eqn
    exact eqn
  have vanish : ∀ p : Fin T.x.n, γ.toAss.fibre p = [(0 : Fin 1)] →
      OpHom.Φ f (pr 0 0) p = 0 := by
    intro p hp
    have eqn := addLeft p hp 0 0 0
    rw [add_zero] at eqn
    exact left_eq_add.1 eqn
  -- Either way, `f` minus its value at the origin factors through the tensor product.
  have lifts : ∀ p : Fin T.x.n, ∃ B : R ⊗[ℤ] M₀ →+ grpF R M₀ (T.c p),
      (γ.toAss.fibre p = [] → ∀ z, B z = 0) ∧
        ∀ (r : R) (m : M₀),
          B (r ⊗ₜ[ℤ] m) + OpHom.Φ f (pr 0 0) p = OpHom.Φ f (pr r m) p := by
    intro p
    rcases dich p with hp | hp
    · refine ⟨0, fun _ _ => rfl, fun r m => ?_⟩
      rw [constAt p hp r m]
      exact zero_add _
    · let bil : R →+ M₀ →+ grpF R M₀ (T.c p) :=
        AddMonoidHom.mk'
          (fun r => AddMonoidHom.mk' (fun m => OpHom.Φ f (pr r m) p) (addRight p hp r))
          fun r r' => AddMonoidHom.ext fun m => addLeft p hp r r' m
      refine ⟨TensorProduct.liftAddHom bil (fun n r m => by
        rw [map_zsmul, map_zsmul]; rfl), fun empty => ?_, fun r m => ?_⟩
      · exact absurd (hp.symm.trans empty) (List.cons_ne_nil _ _)
      · rw [vanish p hp, add_zero]
        exact TensorProduct.liftAddHom_tmul _ _ _ _
  choose A Anil Atmul using lifts
  let Θ : Elt (secObj R M₀ (LM.ofColor .m)) → Elt T := fun u p =>
    A p (u (0 : Fin 1)) + OpHom.Φ f (pr 0 0) p
  have ΘMul : IsFibMultilinear γ.toAss Θ := by
    intro p
    rcases dich p with hp | hp
    · exact ⟨fun u v _ => congrArg (· + OpHom.Φ f (pr 0 0) p)
          ((Anil p hp _).trans (Anil p hp _).symm),
        fun u i hi => absurd hi (by
          rw [hp]
          exact List.not_mem_nil)⟩
    · refine ⟨fun u v agree => ?_, fun u i hi y z => ?_⟩
      · exact congrArg (fun q => A p q + OpHom.Φ f (pr 0 0) p)
          (agree (0 : Fin 1) (by
            rw [hp]
            exact List.mem_singleton_self _))
      · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
        change A p (Function.update u (0 : Fin 1) (y + z) (0 : Fin 1)) +
            OpHom.Φ f (pr 0 0) p =
          (A p (Function.update u (0 : Fin 1) y (0 : Fin 1)) + OpHom.Φ f (pr 0 0) p) +
            (A p (Function.update u (0 : Fin 1) z (0 : Fin 1)) + OpHom.Φ f (pr 0 0) p)
        rw [vanish p hp]
        iterate 3 rw [add_zero]
        have atPt := fun q => Function.update_self
          (β := fun j => grpF R M₀ ((secObj R M₀ (LM.ofColor .m)).c j)) (0 : Fin 1) q u
        refine (congrArg (A p) (atPt (y + z))).trans ?_
        refine (map_add (A p) y z).trans ?_
        exact congrArg₂ (· + ·) (congrArg (A p) (atPt y)).symm
          (congrArg (A p) (atPt z)).symm
  have factor : ∀ (w : Elt (pairObj R M₀)) (p : Fin T.x.n),
      Θ (OpHom.Φ (actD R M₀) w) p = OpHom.Φ f w p := by
    intro w p
    change A p ((w (0 : Fin 2) : R) ⊗ₜ[ℤ] (w (1 : Fin 2) : M₀)) +
      OpHom.Φ f (pr 0 0) p = _
    exact (Atmul p (w (0 : Fin 2)) (w (1 : Fin 2))).trans
      (congrArg (fun q => OpHom.Φ f q p) (pr_eta w))
  refine ⟨⟨γ, Θ, ΘMul⟩,
    ⟨opHom_ext over (funext fun w => funext fun p => factor w p), rfl⟩, ?_⟩
  -- For uniqueness, compare two affine maps on `R ⊗ M₀` on pure tensors.
  rintro e ⟨hcomp, hover⟩
  refine opHom_ext hover (funext fun t => funext fun p => ?_)
  let U : R ⊗[ℤ] M₀ → grpF R M₀ (T.c p) := fun q =>
    OpHom.Φ e (Function.update t (0 : Fin 1) q) p
  let V : R ⊗[ℤ] M₀ → grpF R M₀ (T.c p) := fun q => Θ (Function.update t (0 : Fin 1) q) p
  have affine : ∀ (a : Ass.Hom 1 T.x.n) (Ω : Elt (secObj R M₀ (LM.ofColor .m)) → Elt T),
      IsFibMultilinear a Ω → ∀ y z : R ⊗[ℤ] M₀,
        Ω (Function.update t (0 : Fin 1) (y + z)) p + Ω (Function.update t (0 : Fin 1) 0) p =
          Ω (Function.update t (0 : Fin 1) y) p + Ω (Function.update t (0 : Fin 1) z) p :=
    fun a Ω hΩ y z => hΩ.add_update p t (0 : Fin 1) y z
  have onPure : ∀ r m, Function.update t (0 : Fin 1) (r ⊗ₜ[ℤ] m) =
      OpHom.Φ (actD R M₀) (pr r m) := by
    intro r m
    refine funext fun i => ?_
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
    exact Function.update_self _ _ _
  have sameTmul : ∀ (r : R) (m : M₀), U (r ⊗ₜ[ℤ] m) = V (r ⊗ₜ[ℤ] m) := by
    intro r m
    refine (congrArg (fun q => OpHom.Φ e q p) (onPure r m)).trans ?_
    refine (congrArg (fun q => OpHom.Φ q (pr r m) p) hcomp).trans ?_
    exact (factor (pr r m) p).symm.trans (congrArg (fun q => Θ q p) (onPure r m).symm)
  have sameZero : U 0 = V 0 := by
    have eqn := sameTmul 0 0
    rwa [TensorProduct.zero_tmul] at eqn
  have same : ∀ q, U q = V q := fun q =>
    TensorProduct.induction_on q sameZero sameTmul fun y z hy hz => by
      have eU := affine _ _ (OpHom.mult e) y z
      have eV := affine _ _ ΘMul y z
      change U (y + z) + U 0 = U y + U z at eU
      change V (y + z) + V 0 = V y + V z at eV
      rw [hy, hz, sameZero, ← eV] at eU
      exact add_right_cancel eU
  refine (congrArg (fun q => OpHom.Φ e q p)
    (Function.update_eq_self (0 : Fin 1) t)).symm.trans ?_
  exact (same (t (0 : Fin 1))).trans
    (congrArg (fun q => Θ q p) (Function.update_eq_self _ t))

/-- Composing `id ⊗ λ` with the projection of the section to `R` gives the projection
`(R, M₀) → R`. -/
private theorem gD_inertA :
    gD R M₀ ≫ (secR R M₀).map (LM.inertA 0) = paD R M₀ := by
  refine opHom_ext (Category.id_comp _) (funext fun w => funext fun i => ?_)
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
  refine (evalΦ_singleton (LM.inertA 0) (gΦ w)
    (l := (0 : Fin 2)) (k := (0 : Fin 1)) rfl).trans ?_
  exact recolor_self LM.Color.a (w (0 : Fin 2))

/-- The square formed by `id ⊗ λ`, `λ` and the two projections to the module colour
commutes. -/
private theorem pmD_lamD :
    pmD R M₀ ≫ lamD R M₀ = gD R M₀ ≫ (secR R M₀).map LM.inertM := by
  refine opHom_ext ((Category.comp_id _).trans (Category.id_comp _).symm)
    (funext fun w => funext fun i => ?_)
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
  exact ((evalΦ_singleton LM.inertM (gΦ w)
    (l := (1 : Fin 2)) (k := (0 : Fin 1)) rfl).trans
      (recolor_self LM.Color.m _)).symm

/-- Acting after `id ⊗ λ` sends `(r, x)` to `r • (1 ⊗ x) = r ⊗ x`. -/
private theorem gD_act :
    gD R M₀ ≫ (secR R M₀).map (LM.act 1) = actD R M₀ := by
  have scale : ∀ (r : R) (m : M₀), r • ((1 : R) ⊗ₜ[ℤ] m) = r ⊗ₜ[ℤ] m := by
    intro r m
    rw [TensorProduct.smul_tmul']
    rw [smul_eq_mul, mul_one]
  refine opHom_ext (Category.id_comp _) (funext fun w => funext fun i => ?_)
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
  change (0 : R →+ R ⊗[ℤ] M₀) (prodL (rOf (gΦ w)) [0, 1]) +
      actL (rOf (gΦ w)) (nOf (gΦ w)) [0, 1] =
    ((w (0 : Fin 2) : R) ⊗ₜ[ℤ] (w (1 : Fin 2) : M₀) : R ⊗[ℤ] M₀)
  rw [AddMonoidHom.zero_apply]
  rw [zero_add]
  exact scale (w (0 : Fin 2)) (w (1 : Fin 2))

/-- Test (Lurie, Higher Algebra, Definition 4.2.4.1, the classical case of p. 529): let `R` be
an associative ring and `M₀` an abelian group, and work in the LM-operad `qR` of discrete left
modules. The map `λ : M₀ → R ⊗ M₀`, `x ↦ 1 ⊗ x`, exhibits `R ⊗ M₀` (that is, `moduleOverR`, a left
module over the associative algebra `algebraR` given by `R`) as the free left `R`-module generated
by `M₀`. Concretely, the multimorphism `(R, M₀) → R ⊗ M₀`, `(r, x) ↦ r ⊗ x`, is `qR`-coCartesian.
Catalogue: ht-def-free-module-2. -/
theorem exhibitsFreeModule_tensor : ExhibitsFreeModule (qR R M₀)
    (moduleOverR R M₀) (ComposableArrows.mk₁ (lamD R M₀)) := by
  unfold ExhibitsFreeModule
  rw [leftModuleSection_moduleOverR]
  refine ⟨qR_mk₁ _, ComposableArrows.ext₀ rfl, ?_⟩
  -- the edge `id ⊗ λ`, followed by the four triangles
  refine ⟨ComposableArrows.mk₁ (gD R M₀), ?_⟩
  refine ⟨ComposableArrows.mk₂ (gD R M₀) ((secR R M₀).map (LM.inertA 0)), ?_⟩
  refine ⟨ComposableArrows.mk₂ (gD R M₀) ((secR R M₀).map LM.inertM), ?_⟩
  refine ⟨ComposableArrows.mk₂ (pmD R M₀) (lamD R M₀), ?_⟩
  refine ⟨ComposableArrows.mk₂ (gD R M₀) ((secR R M₀).map (LM.act 1)), ?_⟩
  refine ⟨qR_mk₁ _,
    nerve.δ₂_mk₂_eq _ _, (nerve.δ₀_mk₂_eq _ _).trans (sR_lmEdge _).symm, ?toRing,
    nerve.δ₂_mk₂_eq _ _, (nerve.δ₀_mk₂_eq _ _).trans (sR_lmEdge _).symm, ?toGroup,
    nerve.δ₀_mk₂_eq _ _, ?square,
    nerve.δ₂_mk₂_eq _ _, (nerve.δ₀_mk₂_eq _ _).trans (sR_lmEdge _).symm, ?action⟩
  case toRing =>
    rw [nerve.δ₁_mk₂_eq (gD R M₀) ((secR R M₀).map (LM.inertA 0))]
    rw [gD_inertA]
    exact isInertOverLM_oneHom _ _ _
  case toGroup =>
    rw [nerve.δ₂_mk₂_eq]
    exact isInertOverLM_oneHom _ _ _
  case square =>
    rw [nerve.δ₁_mk₂_eq (pmD R M₀) (lamD R M₀), pmD_lamD,
      nerve.δ₁_mk₂_eq (gD R M₀) ((secR R M₀).map LM.inertM)]
    rfl
  case action =>
    rw [nerve.δ₁_mk₂_eq (gD R M₀) ((secR R M₀).map (LM.act 1))]
    rw [gD_act]
    exact isCocartesianEdge_comp_up _ _
      (isCocartesianEdge_nerveMap _ _ isStrongCocart_actD)

end Oracle

section NonInstance

variable {D : Type} [Category.{0} D]

/-- For composable arrows `u, v, w`, the three faces of the `3`-simplex `(u, v, w)` of the
nerve opposite to the vertices `3`, `2` and `1`. -/
private theorem nerve_δ_mk₃ {a b c d : D}
    (u : a ⟶ b) (v : b ⟶ c) (w : c ⟶ d) :
    (nerve D).δ 3 (ComposableArrows.mk₃ u v w) = ComposableArrows.mk₂ u v ∧
      (nerve D).δ 2 (ComposableArrows.mk₃ u v w) = ComposableArrows.mk₂ u (v ≫ w) ∧
      (nerve D).δ 1 (ComposableArrows.mk₃ u v w) = ComposableArrows.mk₂ (u ≫ v) w := by
  refine ⟨?_, ?_, ?_⟩ <;> refine ComposableArrows.ext₂ rfl rfl rfl ?_ ?_
  all_goals
    simp only [Nat.reduceAdd, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, ComposableArrows.map', homOfLE_leOfHom,
      ComposableArrows.obj']
  all_goals
    erw [eqToHom_refl, eqToHom_refl,
      Category.id_comp, Category.comp_id]
  all_goals rfl

/-- The map `Δ[2] ⟶ N(D)` classifying the composable pair `(u, v)`. -/
private abbrev tri {a b c : D} (u : a ⟶ b) (v : b ⟶ c) :
    Δ[2] ⟶ nerve D :=
  yonedaEquiv.symm (ComposableArrows.mk₂ u v)

/-- Restricting `tri u v` to its `i`-th face classifies the `i`-th face of `(u, v)`. -/
private theorem δ_comp_tri {a b c : D} (u : a ⟶ b) (v : b ⟶ c) (i : Fin 3) :
    stdSimplex.δ i ≫ tri u v =
      yonedaEquiv.symm ((nerve D).δ i (ComposableArrows.mk₂ u v)) := by
  exact stdSimplex.δ_comp_yonedaEquiv_symm _ _

/-- The second arrow of a composable pair can be recovered from the map `tri`. -/
private theorem arrow_of_tri {a b c a' b' c' : D}
    {u : a ⟶ b} {v : b ⟶ c} {u' : a' ⟶ b'} {v' : b' ⟶ c'}
    (same : tri u v = tri u' v') : Arrow.mk v = Arrow.mk v' :=
  congrArg (fun F : ComposableArrows D 2 => Arrow.mk (F.map' 1 2))
    (yonedaEquiv.symm.injective same)

/-- Suppose `v ≠ v'` are arrows out of the target of `u` with `u ≫ v = u ≫ v'`, and that
`p` sends the triangles `(u, v)` and `(u, v')` to the same simplex. Then the edge `u` of the nerve
is not `p`-coCartesian: the left horn `Λ[3, 0]` with faces `(u ≫ v, 𝟙)`, `(u, v')` and `(u, v)` has
no filler. -/
private theorem not_isCocartesianEdge_nerve_of_ne
    {Z : SSet.{0}} (p : nerve D ⟶ Z)
    {x₀ x₁ x₂ : D} (u : x₀ ⟶ x₁) (v v' : x₁ ⟶ x₂)
    (huv : u ≫ v = u ≫ v') (vne : v ≠ v')
    (sameImg : tri u v' ≫ p = tri u v ≫ p) :
    ¬ IsCocartesianEdge p (ComposableArrows.mk₁ u) := by
  intro cocart
  -- the faces of the horn; index `0` only holds a dummy value
  let face : ∀ k : Fin 4, k ≠ 0 → (Δ[2] ⟶ nerve D) := fun k _ =>
    ![tri u v, tri (u ≫ v) (𝟙 x₂), tri u v', tri u v] k
  have compat : horn.IsCompatible face := by
    rw [horn.isCompatible_iff]
    intro k l hk hl hkl
    fin_cases k <;> fin_cases l <;>
      first
      | exact absurd rfl hk
      | exact absurd hkl (by decide)
      | skip
    · change stdSimplex.δ 1 ≫ tri (u ≫ v) (𝟙 x₂) = stdSimplex.δ 1 ≫ tri u v'
      rw [δ_comp_tri, nerve.δ₁_mk₂_eq, δ_comp_tri, nerve.δ₁_mk₂_eq,
        Category.comp_id, huv]
    · change stdSimplex.δ 2 ≫ tri (u ≫ v) (𝟙 x₂) = stdSimplex.δ 1 ≫ tri u v
      rw [δ_comp_tri, nerve.δ₂_mk₂_eq, δ_comp_tri, nerve.δ₁_mk₂_eq]
    · change stdSimplex.δ 2 ≫ tri u v' = stdSimplex.δ 2 ≫ tri u v
      rw [δ_comp_tri, nerve.δ₂_mk₂_eq, δ_comp_tri, nerve.δ₂_mk₂_eq]
  -- the horn starts with the edge `u`
  have firstEdge :
      horn.edge.{0} 3 0 0 1 (Fin.zero_le _) (by decide) = yonedaEquiv
        (stdSimplex.{0}.δ 2 ≫ horn.ι.{0} 0 3 (by decide)) :=
    Subtype.ext <| stdSimplex.ext _ _ <| by decide
  have descEdge : compat.desc.app _
      (horn.edge 3 0 0 1 (Fin.zero_le _) (by decide)) = ComposableArrows.mk₁ u := by
    rw [firstEdge, ← yonedaEquiv_comp, Category.assoc, compat.ι_desc]
    change yonedaEquiv (stdSimplex.δ 2 ≫ tri u v) = _
    rw [δ_comp_tri, Equiv.apply_symm_apply,
      nerve.δ₂_mk₂_eq]
  -- in `Z` the simplex `(u, v, 𝟙)` provides a filler
  let fill : Δ[3] ⟶ Z := yonedaEquiv.symm (ComposableArrows.mk₃ u v (𝟙 x₂)) ≫ p
  obtain ⟨opp₃, opp₂, opp₁⟩ := nerve_δ_mk₃ u v (𝟙 x₂)
  have square :
      CommSq compat.desc Λ[3, 0].ι p fill := by
    refine ⟨horn.hom_ext' fun k hk => ?_⟩
    rw [compat.ι_desc_assoc, horn.ι_ι_assoc]
    rw [← Category.assoc]
    erw [stdSimplex.δ_comp_yonedaEquiv_symm _ _]
    fin_cases k
    · exact absurd rfl hk
    · change tri (u ≫ v) (𝟙 x₂) ≫ p = _
      rw [show (⟨1, by decide⟩ : Fin 4) = 1 from rfl, opp₁]
    · change tri u v' ≫ p = _
      rw [show (⟨2, by decide⟩ : Fin 4) = 2 from rfl, opp₂, Category.comp_id, sameImg]
    · change tri u v ≫ p = _
      rw [show (⟨3, by decide⟩ : Fin 4) = 3 from rfl, opp₃]
  -- lifting it gives a chain `(f₀, f₁, f₂)` in `D` whose faces are the chosen ones
  obtain ⟨⟨lift₃, hlift, -⟩⟩ := cocart 1 _ fill descEdge square
  obtain ⟨chain, rfl⟩ := yonedaEquiv.symm.surjective lift₃
  obtain ⟨_, _, _, _, f₀, f₁, f₂, rfl⟩ := ComposableArrows.mk₃_surjective chain
  obtain ⟨top, mid, low⟩ := nerve_δ_mk₃ f₀ f₁ f₂
  have faceEq : ∀ (k : Fin 4) (hk : k ≠ 0), yonedaEquiv.symm ((nerve D).δ k
      (ComposableArrows.mk₃ f₀ f₁ f₂)) = face k hk := fun k hk => by
    have eqn := compat.ι_desc k hk
    rw [← hlift, ← Category.assoc, horn.ι_ι] at eqn
    erw [stdSimplex.δ_comp_yonedaEquiv_symm _ _] at eqn
    exact eqn
  have eqTop : tri f₀ f₁ = tri u v := by
    have eqn := faceEq 3 (by decide)
    rw [top] at eqn
    exact eqn
  have eqMid : tri f₀ (f₁ ≫ f₂) = tri u v' := by
    have eqn := faceEq 2 (by decide)
    rw [mid] at eqn
    exact eqn
  have eqLow : tri (f₀ ≫ f₁) f₂ = tri (u ≫ v) (𝟙 x₂) := by
    have eqn := faceEq 1 (by decide)
    rw [low] at eqn
    exact eqn
  have collapse :=
    (arrow_comp f₁ f₂ v (𝟙 x₂) (arrow_of_tri eqTop) (arrow_of_tri eqLow)).symm.trans
      (arrow_of_tri eqMid)
  rw [Category.comp_id] at collapse
  exact vne (arrow_eq collapse)

/-- If two edges of a nerve are equal, so are the arrows they come from. -/
private theorem arrow_of_mk₁ {a b a' b' : D}
    {s : a ⟶ b} {t : a' ⟶ b'}
    (same : ComposableArrows.mk₁ s = ComposableArrows.mk₁ t) :
    Arrow.mk s = Arrow.mk t :=
  congrArg (fun F : ComposableArrows D 1 => Arrow.mk F.hom) same

/-- `N(G)` sends the `2`-simplices `(u, v)` and `(u, v')` to the same simplex whenever
`G.map v = G.map v'`. -/
private theorem nerveMap_app_mk₂_congr {C : Type}
    [Category.{0} C] (G : D ⥤ C) {a b c : D}
    (u : a ⟶ b) (v v' : b ⟶ c) (same : G.map v = G.map v') :
    (nerveMap G).app (op ⦋2⦌)
        (ComposableArrows.mk₂ u v) =
      (nerveMap G).app (op ⦋2⦌)
        (ComposableArrows.mk₂ u v') := by
  refine ComposableArrows.ext₂ rfl rfl rfl ?_ ?_ <;>
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  · rfl
  · exact same

end NonInstance

section ZeroLam

variable {R : Type} [Ring R] {M₀ : Type} [AddCommGroup M₀]

variable (R M₀) in
/-- The zero map `M₀ → R ⊗ M₀` over the identity of `m`, which will be tried as `λ`. -/
def zeroLamD :
    (⟨LM.ofColor .m, fun _ => .genL⟩ : OpObj (grpF R M₀)) ⟶ secObj R M₀ (LM.ofColor .m) :=
  oneHom (𝟙 _) (0 : Fin 1) rfl 0

/-- The coordinates of the map `(r, x) ↦ (r, 0)` that underlies `id ⊗ 0`. -/
def gΦ₀ (w : Elt (pairObj R M₀)) : Elt (secObj R M₀ (LM.tuple 1)) := fun k =>
  match k with
  | ⟨0, _⟩ => (w (0 : Fin 2) : R)
  | ⟨1, _⟩ => (0 : R ⊗[ℤ] M₀)
  | ⟨d + 2, hd⟩ =>
    absurd hd (by change ¬ d + 2 < 2; omega)

variable (R M₀) in
/-- The morphism `id ⊗ 0 : (R, M₀) → (R, R ⊗ M₀)` over the identity of `(a, m)`. -/
def gD₀ : pairObj R M₀ ⟶
    secObj R M₀ (LM.tuple 1) :=
  ⟨𝟙 _, gΦ₀, fun l => by
    have fib : ∀ k, k ∈ (LM.Hom.toAss (𝟙 (LM.tuple 1))).fibre l ↔ k = l :=
      fun _ => List.mem_singleton
    refine ⟨fun x y agree => ?_, fun x k hk v w => ?_⟩
    · have atl := agree l ((fib l).2 rfl)
      rcases l with ⟨_ | _ | d, hd⟩
      · exact atl
      · rfl
      · exact absurd hd (by change ¬ d + 2 < 2; omega)
    · obtain rfl := (fib k).1 hk
      rcases k with ⟨_ | _ | d, hd⟩
      · change Function.update x ⟨0, hd⟩ (v + w) ⟨0, hd⟩ =
          Function.update x ⟨0, hd⟩ v ⟨0, hd⟩ + Function.update x ⟨0, hd⟩ w ⟨0, hd⟩
        simp only [Function.update_self]
      · exact (zero_add (0 : R ⊗[ℤ] M₀)).symm
      · exact absurd hd (by change ¬ d + 2 < 2; omega)⟩

variable (R M₀) in
/-- The zero endomorphism of `R ⊗ M₀` over the identity of `m`. -/
def zeroEnd :
    (secR R M₀).obj (LM.ofColor .m) ⟶
      (secR R M₀).obj (LM.ofColor .m) :=
  oneHom (𝟙 _) (0 : Fin 1) rfl 0

/-- `id ⊗ 0` followed by the projection to `R` is the projection `(R, M₀) → R`. -/
private theorem gD₀_inertA :
    gD₀ R M₀ ≫ (secR R M₀).map (LM.inertA 0) = paD R M₀ := by
  have fib : (LM.Hom.toAss (LM.inertA 0)).fibre (0 : Fin 1) = [(0 : Fin 2)] := rfl
  refine opHom_ext (Category.id_comp _) (funext fun w => funext fun k => ?_)
  obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact (evalΦ_singleton (LM.inertA 0) (gΦ₀ w) fib).trans
    (recolor_self LM.Color.a (w (0 : Fin 2)))

/-- `id ⊗ 0` followed by the projection to `R ⊗ M₀` is the projection `(R, M₀) → M₀`
followed by the zero map. -/
private theorem pmD_zeroLamD :
    pmD R M₀ ≫ zeroLamD R M₀ =
      gD₀ R M₀ ≫ (secR R M₀).map LM.inertM := by
  have fib : (LM.Hom.toAss LM.inertM).fibre (0 : Fin 1) = [(1 : Fin 2)] := rfl
  refine opHom_ext ((Category.comp_id _).trans (Category.id_comp _).symm)
    (funext fun w => funext fun k => ?_)
  obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact
    (AddMonoidHom.zero_apply _).trans ((evalΦ_singleton LM.inertM (gΦ₀ w) fib).trans
      (recolor_self LM.Color.m _)).symm

/-- Over a nontrivial ring `R`, the pure tensor `1 ⊗ 1` in `R ⊗ ℤ` does not vanish. -/
private theorem one_tmul_one_ne_zero [Nontrivial R] :
    ((1 : R) ⊗ₜ[ℤ] (1 : ℤ) : R ⊗[ℤ] ℤ) ≠ 0 := by
  intro vanish
  have collapse : (1 : R) = 0 := calc
    (1 : R) = TensorProduct.rid ℤ R ((1 : R) ⊗ₜ[ℤ] (1 : ℤ)) := by
      rw [TensorProduct.rid_tmul, one_smul]
    _ = 0 := by rw [vanish, map_zero]
  exact one_ne_zero collapse

/-- Non-instance (Lurie, Higher Algebra, Definition 4.2.4.1): let `S` be a nontrivial ring and
`M₀ = ℤ` in the ring model `qR`. Then `λ = 0 : ℤ → S ⊗ ℤ` does not exhibit `S ⊗ ℤ` as the free left
`S`-module generated by `ℤ`. Every condition but the last holds, for `g = id ⊗ 0` with the inert
projections and triangles. The last one fails: whatever the witnesses, the triangles
force the action composite `(S, ℤ) → S ⊗ ℤ` to be `0`, so it does not separate the endomorphisms
`𝟙` and `0` of its target and cannot be `qR`-coCartesian. A definition without the coCartesian
(equivalence) condition is detected by this example.
Catalogue: ht-def-free-module-2. -/
theorem not_exhibitsFreeModule_zeroLamD
    (S : Type) [Ring S] [Nontrivial S] :
    ((qR S ℤ).app (op ⦋1⦌)
          (ComposableArrows.mk₁ (zeroLamD S ℤ)) =
        lmEdge (𝟙 (LM.ofColor .m)) ∧
      (nerve (OpObj (grpF S ℤ))).δ 0
          (ComposableArrows.mk₁ (zeroLamD S ℤ)) =
        (leftModuleSection (qR S ℤ) (moduleOverR S ℤ)).app _
          (lmVertex (LM.ofColor .m)) ∧
      ∃ (e : (nerve (OpObj (grpF S ℤ))) _⦋1⦌)
        (ta tm r s : (nerve (OpObj (grpF S ℤ))) _⦋2⦌),
        (qR S ℤ).app _ e =
          lmEdge (𝟙 (LM.tuple 1)) ∧
        (nerve (OpObj (grpF S ℤ))).δ 2 ta = e ∧
        (nerve (OpObj (grpF S ℤ))).δ 0 ta =
          (leftModuleSection (qR S ℤ) (moduleOverR S ℤ)).app _
            (lmEdge (LM.inertA 0)) ∧
        IsInertOverLM (qR S ℤ) (LM.inertA 0)
          ((nerve (OpObj (grpF S ℤ))).δ 1 ta) ∧
        (nerve (OpObj (grpF S ℤ))).δ 2 tm = e ∧
        (nerve (OpObj (grpF S ℤ))).δ 0 tm =
          (leftModuleSection (qR S ℤ) (moduleOverR S ℤ)).app _
            (lmEdge LM.inertM) ∧
        IsInertOverLM (qR S ℤ) LM.inertM
          ((nerve (OpObj (grpF S ℤ))).δ 2 r) ∧
        (nerve (OpObj (grpF S ℤ))).δ 0 r =
          ComposableArrows.mk₁ (zeroLamD S ℤ) ∧
        (nerve (OpObj (grpF S ℤ))).δ 1 r =
          (nerve (OpObj (grpF S ℤ))).δ 1 tm ∧
        (nerve (OpObj (grpF S ℤ))).δ 2 s = e ∧
        (nerve (OpObj (grpF S ℤ))).δ 0 s =
          (leftModuleSection (qR S ℤ) (moduleOverR S ℤ)).app _
            (lmEdge (LM.act 1))) ∧
      ¬ ExhibitsFreeModule (qR S ℤ) (moduleOverR S ℤ)
        (ComposableArrows.mk₁ (zeroLamD S ℤ)) := by
  unfold ExhibitsFreeModule
  rw [leftModuleSection_moduleOverR]
  refine ⟨⟨qR_mk₁ _, ComposableArrows.ext₀ rfl, ?_⟩, ?_⟩
  · refine ⟨ComposableArrows.mk₁ (gD₀ S ℤ), ?_⟩
    refine ⟨ComposableArrows.mk₂ (gD₀ S ℤ) ((secR S ℤ).map (LM.inertA 0)), ?_⟩
    refine ⟨ComposableArrows.mk₂ (gD₀ S ℤ) ((secR S ℤ).map LM.inertM), ?_⟩
    refine ⟨ComposableArrows.mk₂ (pmD S ℤ) (zeroLamD S ℤ), ?_⟩
    refine ⟨ComposableArrows.mk₂ (gD₀ S ℤ) ((secR S ℤ).map (LM.act 1)), ?_⟩
    refine ⟨qR_mk₁ _, nerve.δ₂_mk₂_eq _ _,
      (nerve.δ₀_mk₂_eq _ _).trans (sR_lmEdge _).symm, ?onRing, nerve.δ₂_mk₂_eq _ _,
      (nerve.δ₀_mk₂_eq _ _).trans (sR_lmEdge _).symm, ?onGroup, nerve.δ₀_mk₂_eq _ _,
      ?sides, nerve.δ₂_mk₂_eq _ _, (nerve.δ₀_mk₂_eq _ _).trans (sR_lmEdge _).symm⟩
    case onRing =>
      rw [nerve.δ₁_mk₂_eq (gD₀ S ℤ) ((secR S ℤ).map (LM.inertA 0))]
      rw [gD₀_inertA]
      exact isInertOverLM_oneHom _ _ _
    case onGroup =>
      rw [nerve.δ₂_mk₂_eq]
      exact isInertOverLM_oneHom _ _ _
    case sides =>
      rw [nerve.δ₁_mk₂_eq (pmD S ℤ) (zeroLamD S ℤ),
        nerve.δ₁_mk₂_eq (gD₀ S ℤ) ((secR S ℤ).map LM.inertM),
        pmD_zeroLamD]
      rfl
  -- conversely, take arbitrary witnesses and present them by arrows
  rintro ⟨-, -, e, ta, tm, r, s, -, -, -, -,
    mFace₂, mFace₀, -, rFace₀, rFace₁, sFace₂, sFace₀, cocart⟩
  obtain ⟨_, _, w, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain ⟨_, _, _, m₁, m₂, rfl⟩ := ComposableArrows.mk₂_surjective tm
  obtain ⟨_, _, _, a₁, a₂, rfl⟩ := ComposableArrows.mk₂_surjective r
  obtain ⟨_, _, _, b₁, b₂, rfl⟩ := ComposableArrows.mk₂_surjective s
  rw [sR_lmEdge] at mFace₀ sFace₀
  rw [nerve.δ₂_mk₂_eq] at mFace₂ sFace₂
  rw [nerve.δ₀_mk₂_eq] at mFace₀ sFace₀ rFace₀
  rw [nerve.δ₁_mk₂_eq, nerve.δ₁_mk₂_eq] at rFace₁
  rw [nerve.δ₁_mk₂_eq] at cocart
  -- only `w` and `a₁` are free; the faces fix the remaining arrows
  obtain ⟨rfl, rfl, -⟩ := (Arrow.mk_eq_mk_iff _ _).1 (arrow_of_mk₁ sFace₂)
  have same₁ : b₁ = w := arrow_eq (arrow_of_mk₁ sFace₂)
  subst b₁
  obtain ⟨rfl, rfl, -⟩ := (Arrow.mk_eq_mk_iff _ _).1 (arrow_of_mk₁ sFace₀)
  have same₂ : b₂ = (secR S ℤ).map (LM.act 1) := arrow_eq (arrow_of_mk₁ sFace₀)
  subst same₂
  obtain ⟨rfl, rfl, -⟩ := (Arrow.mk_eq_mk_iff _ _).1 (arrow_of_mk₁ mFace₂)
  have same₃ : m₁ = w := arrow_eq (arrow_of_mk₁ mFace₂)
  subst m₁
  obtain ⟨-, rfl, -⟩ := (Arrow.mk_eq_mk_iff _ _).1 (arrow_of_mk₁ mFace₀)
  have same₄ : m₂ = (secR S ℤ).map LM.inertM := arrow_eq (arrow_of_mk₁ mFace₀)
  subst same₄
  obtain ⟨rfl, rfl, -⟩ := (Arrow.mk_eq_mk_iff _ _).1 (arrow_of_mk₁ rFace₀)
  have same₅ : a₂ = zeroLamD S ℤ := arrow_eq (arrow_of_mk₁ rFace₀)
  subst same₅
  obtain ⟨rfl, -, -⟩ := (Arrow.mk_eq_mk_iff _ _).1 (arrow_of_mk₁ rFace₁)
  have square : a₁ ≫ zeroLamD S ℤ = w ≫ (secR S ℤ).map LM.inertM :=
    arrow_eq (arrow_of_mk₁ rFace₁)
  -- so `w` is zero in the module coordinate, and acting after `w` gives zero
  have fib : (LM.Hom.toAss LM.inertM).fibre (0 : Fin 1) = [(1 : Fin 2)] := rfl
  have modZero : ∀ t, nOf (OpHom.Φ w t) (1 : Fin 2) = 0 := fun t =>
    ((evalΦ_singleton LM.inertM (OpHom.Φ w t) fib).trans
        (recolor_self LM.Color.m _)).symm.trans
      ((congrArg (fun q => OpHom.Φ q t (0 : Fin 1)) square).symm.trans
        (AddMonoidHom.zero_apply _))
  have actZero : ∀ t k, OpHom.Φ (w ≫ (secR S ℤ).map (LM.act 1)) t k = 0 := fun t k => by
    obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    change (0 : S →+ S ⊗[ℤ] ℤ) (prodL (rOf (OpHom.Φ w t)) [0, 1]) +
      actL (rOf (OpHom.Φ w t)) (nOf (OpHom.Φ w t)) [0, 1] = 0
    rw [AddMonoidHom.zero_apply]
    rw [zero_add]
    change rOf (OpHom.Φ w t) 0 • nOf (OpHom.Φ w t) 1 = 0
    rw [modZero t, smul_zero]
  refine not_isCocartesianEdge_nerve_of_ne (qR S ℤ)
    (w ≫ (secR S ℤ).map (LM.act 1)) (𝟙 _) (zeroEnd S ℤ)
    (opHom_ext rfl (funext fun t => funext fun k => ?_)) (fun idZero => ?_) ?_ cocart
  · exact (actZero t k).trans (AddMonoidHom.zero_apply _).symm
  · have atOne :=
      congrArg (fun q => OpHom.Φ q (fun _ => (1 : S) ⊗ₜ[ℤ] (1 : ℤ)) (0 : Fin 1)) idZero
    exact one_tmul_one_ne_zero (atOne.trans (AddMonoidHom.zero_apply _))
  · have viaZero := yonedaEquiv_symm_comp (n := ⦋2⦌) (X := nerve (OpObj (grpF S ℤ)))
      (ComposableArrows.mk₂ (w ≫ (secR S ℤ).map (LM.act 1))
        (zeroEnd S ℤ)) (qR S ℤ)
    have viaId := yonedaEquiv_symm_comp (n := ⦋2⦌) (X := nerve (OpObj (grpF S ℤ)))
      (ComposableArrows.mk₂ (w ≫ (secR S ℤ).map (LM.act 1))
        (𝟙 _)) (qR S ℤ)
    exact viaZero.trans ((congrArg _ (ULift.ext _ _ (nerveMap_app_mk₂_congr (opπ (grpF S ℤ))
      (w ≫ (secR S ℤ).map (LM.act 1)) (zeroEnd S ℤ) (𝟙 _) rfl))).trans viaId.symm)

end ZeroLam

section Oracle

end Oracle

end SSet.FreeModuleModel

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.LeftModule.Free

section Arrows
variable {D : Type} [Category.{0} D]

theorem arrow_conj {a b a' b' : D}
    (u : a ⟶ b) (ha : a' = a) (hb : b = b') :
    Arrow.mk (eqToHom ha ≫ u ≫ eqToHom hb) =
      Arrow.mk u := by
  obtain rfl := ha
  obtain rfl := hb
  simp

theorem arrow_comp {a₀ a₁ a₂ b₀ b₁ b₂ : D}
    (p : a₀ ⟶ a₁) (q : a₁ ⟶ a₂) (r : b₀ ⟶ b₁) (s : b₁ ⟶ b₂)
    (hpr : Arrow.mk p = Arrow.mk r)
    (hqs : Arrow.mk q = Arrow.mk s) :
    Arrow.mk (p ≫ q) = Arrow.mk (r ≫ s) := by
  obtain ⟨rfl, rfl, epr⟩ := (Arrow.mk_eq_mk_iff _ _).1 hpr
  obtain ⟨_, rfl, eqs⟩ := (Arrow.mk_eq_mk_iff _ _).1 hqs
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at epr eqs
  subst epr
  subst eqs
  rfl

theorem arrow_map {E : Type} [Category.{0} E]
    (P : D ⥤ E) {a b a' b' : D} {u : a ⟶ b} {v : a' ⟶ b'}
    (huv : Arrow.mk u = Arrow.mk v) :
    Arrow.mk (P.map u) = Arrow.mk (P.map v) :=
  congrArg (fun w : Arrow D => Arrow.mk (P.map w.hom)) huv

theorem arrow_eq {s t : D} {u v : s ⟶ t}
    (huv : Arrow.mk u = Arrow.mk v) : u = v := by
  obtain ⟨_, _, euv⟩ := (Arrow.mk_eq_mk_iff _ _).1 huv
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using euv

end Arrows

/-- The 1-categorical notion of a `P`-coCartesian morphism `u : a ⟶ b`: each `v` out of `a`
factors uniquely through `u` over any prescribed factorisation of `P.map v` through `P.map u`. -/
def IsStrongCocart
    {D E : Type} [Category.{0} D] [Category.{0} E]
    (P : D ⥤ E) {a b : D} (u : a ⟶ b) : Prop :=
  ∀ {c : D} (v : a ⟶ c) (β : P.obj b ⟶ P.obj c), P.map u ≫ β = P.map v →
    ∃! t : b ⟶ c, u ≫ t = v ∧ P.map t = β

theorem IsStrongCocart.of_arrow
    {D E : Type} [Category.{0} D] [Category.{0} E]
    {P : D ⥤ E} {a b a' b' : D} {u : a ⟶ b} {u' : a' ⟶ b'}
    (hu : IsStrongCocart P u) (same : Arrow.mk u' = Arrow.mk u) :
    IsStrongCocart P u' := by
  obtain ⟨rfl, rfl, euu⟩ := (Arrow.mk_eq_mk_iff _ _).1 same
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at euu
  rwa [euu]

section Horn
variable {D E : Type} [Category.{0} D] [Category.{0} E] {m : ℕ}

/-- A monotone map `g` whose image omits some nonzero vertex, seen as a simplex of the horn
`Λ[m+2, 0]`. -/
def hs {r : ℕ} (g : ⦋r⦌ ⟶ ⦋m + 2⦌)
    (hg : ∃ c, c ≠ 0 ∧ ∀ i, g.toOrderHom i ≠ c) :
    (Λ[m + 2, 0] : SSet.{0}) _⦋r⦌ :=
  ⟨stdSimplex.objMk g.toOrderHom, by
    rw [mem_horn_iff_notMem_range]
    obtain ⟨c, c₀, avoid⟩ := hg
    exact ⟨c, c₀, fun ⟨i, hi⟩ => avoid i hi⟩⟩

variable (κ : (Λ[m + 2, 0] : SSet.{0}) ⟶ nerve D)

/-- The image under `κ` of the edge `i → i'` of a simplex `s` of the horn, as an object of the
arrow category. -/
def ar {r : ℕ} (s : (Λ[m + 2, 0] : SSet.{0}) _⦋r⦌)
    (i i' : Fin (r + 1)) (hi : i ≤ i') : Arrow D :=
  Arrow.mk ((κ.app _ s).map (homOfLE hi))

theorem ar_map {r r' : ℕ} (s : (Λ[m + 2, 0] : SSet.{0}) _⦋r⦌)
    (g : ⦋r'⦌ ⟶ ⦋r⦌) (i i' : Fin (r' + 1)) (hi : i ≤ i') :
    ar κ ((Λ[m + 2, 0] : SSet.{0}).map g.op s) i i' hi =
      ar κ s (g.toOrderHom i) (g.toOrderHom i') (g.toOrderHom.monotone hi) := by
  unfold ar
  rw [NatTrans.naturality_apply]
  rfl

theorem ar_eq_of {r r' : ℕ} (s : (Λ[m + 2, 0] : SSet.{0}) _⦋r⦌)
    (s' : (Λ[m + 2, 0] : SSet.{0}) _⦋r'⦌)
    (i i' : Fin (r + 1)) (hi : i ≤ i')
    (j j' : Fin (r' + 1)) (hj : j ≤ j')
    (hsrc : s.1 i = s'.1 j) (htgt : s.1 i' = s'.1 j') :
    ar κ s i i' hi = ar κ s' j j' hj := by
  have sameEdge : (Λ[m + 2, 0] : SSet.{0}).map (SimplexCategory.mkOfLe i i' hi).op s =
      (Λ[m + 2, 0] : SSet.{0}).map (SimplexCategory.mkOfLe j j' hj).op s' :=
    Subtype.ext (DFunLike.ext _ _ fun q => by
      fin_cases q
      · exact hsrc
      · exact htgt)
  have left := ar_map κ s (SimplexCategory.mkOfLe i i' hi) 0 1 (Fin.zero_le _)
  have right := ar_map κ s' (SimplexCategory.mkOfLe j j' hj) 0 1 (Fin.zero_le _)
  rw [sameEdge] at left
  exact left.symm.trans right

theorem one_ne_zero' : (1 : Fin (m + 3)) ≠ 0 := by
  intro bad
  have vals := congrArg Fin.val bad
  simp [Fin.ext_iff] at vals

theorem two_ne_zero' : (2 : Fin (m + 3)) ≠ 0 := by
  intro bad
  have vals := congrArg Fin.val bad
  rw [Fin.val_two] at vals
  simp at vals

theorem one_ne_two' : (1 : Fin (m + 3)) ≠ 2 := by
  intro bad
  have vals := congrArg Fin.val bad
  rw [Fin.val_two] at vals
  simp at vals

/-- A nonzero vertex other than `v`: it is `2` for `v = 1` and `1` otherwise. It also avoids
every `w ≤ v` with `w ≠ 1`. -/
def jOf (v : Fin (m + 3)) : Fin (m + 3) :=
  if v = 1 then 2 else 1

theorem jOf_ne_zero (v : Fin (m + 3)) : jOf v ≠ 0 := by
  by_cases hv : v = 1
  · rw [jOf, if_pos hv]
    exact two_ne_zero'
  · rw [jOf, if_neg hv]
    exact one_ne_zero'

theorem jOf_ne (v : Fin (m + 3)) : jOf v ≠ v := by
  by_cases hv : v = 1
  · rw [jOf, if_pos hv, hv]
    exact one_ne_two'.symm
  · rw [jOf, if_neg hv]
    exact fun bad => hv bad.symm

/-- The `0`-simplex of the horn at `v`. -/
def vtx (v : Fin (m + 3)) :
    (Λ[m + 2, 0] : SSet.{0}) _⦋0⦌ :=
  hs (SimplexCategory.const _ _ v)
    ⟨jOf v, jOf_ne_zero v, fun _ => (jOf_ne v).symm⟩

/-- The object of `D` that `κ` assigns to the vertex `v`. -/
def V (v : Fin (m + 3)) : D :=
  (κ.app _ (vtx v)).obj 0

theorem obj_eq {r : ℕ} (s : (Λ[m + 2, 0] : SSet.{0}) _⦋r⦌)
    (i : Fin (r + 1)) : (κ.app _ s).obj i = V κ (s.1 i) := by
  have same := ar_eq_of κ s (vtx (s.1 i)) i i le_rfl 0 0 le_rfl rfl rfl
  exact congrArg Arrow.left same

/-- The `1`-simplex of the horn from `v` to `w`, given a nonzero vertex distinct from both. -/
def edg (v w : Fin (m + 3)) (hvw : v ≤ w)
    (hc : ∃ c, c ≠ 0 ∧ c ≠ v ∧ c ≠ w) :
    (Λ[m + 2, 0] : SSet.{0}) _⦋1⦌ :=
  hs (SimplexCategory.mkOfLe v w hvw) (by
    obtain ⟨c, c₀, cv, cw⟩ := hc
    exact ⟨c, c₀, fun q => by fin_cases q; exacts [cv.symm, cw.symm]⟩)

/-- The value of `κ` on the edge `v → w`, transported to a morphism between the chosen objects
`V κ v` and `V κ w`. -/
def A (v w : Fin (m + 3)) (hvw : v ≤ w)
    (hc : ∃ c, c ≠ 0 ∧ c ≠ v ∧ c ≠ w) :
    V κ v ⟶ V κ w :=
  eqToHom (obj_eq κ (edg v w hvw hc) 0).symm ≫
    (κ.app _ (edg v w hvw hc)).map (homOfLE (Fin.zero_le 1)) ≫
      eqToHom (obj_eq κ (edg v w hvw hc) 1)

theorem ar_eq_A {r : ℕ} (s : (Λ[m + 2, 0] : SSet.{0}) _⦋r⦌)
    (i i' : Fin (r + 1)) (hi : i ≤ i')
    (hc : ∃ c, c ≠ 0 ∧ c ≠ s.1 i ∧ c ≠ s.1 i') :
    ar κ s i i' hi =
      Arrow.mk (A κ (s.1 i) (s.1 i') (stdSimplex.monotone_apply s.1 hi) hc) := by
  refine Eq.trans ?_ (arrow_conj _ _ _).symm
  exact ar_eq_of κ s (edg (s.1 i) (s.1 i') (stdSimplex.monotone_apply s.1 hi) hc) i i' hi 0 1
    (Fin.zero_le 1) rfl rfl

theorem A_self (v : Fin (m + 3))
    (hc : ∃ c, c ≠ 0 ∧ c ≠ v ∧ c ≠ v) :
    A κ v v le_rfl hc = 𝟙 _ := by
  have same := ar_eq_A κ (vtx v) 0 0 le_rfl hc
  refine arrow_eq ?_
  exact same.symm.trans (congrArg Arrow.mk ((κ.app _ (vtx v)).map_id 0))

theorem A_comp (v w z : Fin (m + 3)) (hvw : v ≤ w) (hwz : w ≤ z)
    (c : Fin (m + 3)) (c₀ : c ≠ 0) (cv : c ≠ v) (cw : c ≠ w) (cz : c ≠ z) :
    A κ v w hvw ⟨c, c₀, cv, cw⟩ ≫ A κ w z hwz ⟨c, c₀, cw, cz⟩ =
      A κ v z (hvw.trans hwz) ⟨c, c₀, cv, cz⟩ := by
  let tri := hs (SimplexCategory.mkOfLeComp v w z hvw hwz) ⟨c, c₀, fun q => by
    fin_cases q; exacts [cv.symm, cw.symm, cz.symm]⟩
  have first := ar_eq_A κ tri 0 1 (by decide) ⟨c, c₀, cv, cw⟩
  have second := ar_eq_A κ tri 1 2 (by decide) ⟨c, c₀, cw, cz⟩
  have long := ar_eq_A κ tri 0 2 (by decide) ⟨c, c₀, cv, cz⟩
  have split := congrArg Arrow.mk ((κ.app _ tri).map_comp
    (homOfLE (by decide : (0 : Fin 3) ≤ 1)) (homOfLE (by decide : (1 : Fin 3) ≤ 2)))
  refine arrow_eq ?_
  exact (arrow_comp _ _ _ _ first.symm second.symm).trans (split.symm.trans long)

theorem jOf_ne_of {v w : Fin (m + 3)}
    (hv : v ≠ 1) (hvw : v ≤ w) : jOf w ≠ v := by
  by_cases hw : w = 1
  · rw [jOf, if_pos hw]
    subst hw
    intro bad
    have small : v.val ≤ 1 := by simpa [Fin.le_iff_val_le_val] using hvw
    have vals := congrArg Fin.val bad
    rw [Fin.val_two] at vals
    omega
  · rw [jOf, if_neg hw]
    exact fun bad => hv bad.symm

theorem eq_zero_of_le_one {v : Fin (m + 3)}
    (hv : v ≠ 1) (hle : v ≤ 1) : v = 0 := by
  have small : v.val ≤ 1 := by simpa [Fin.le_iff_val_le_val] using hle
  have notOne : v.val ≠ 1 := fun bad => hv (Fin.ext (by simpa using bad))
  refine Fin.ext ?_
  rw [Fin.val_zero]
  omega

end Horn

section Lift
variable {D E : Type} [Category.{0} D] [Category.{0} E] (P : D ⥤ E)

/-- If `u` is coCartesian for `P` in the 1-categorical sense, then the edge of `N(D)` it defines
is coCartesian for `N(P)`. -/
theorem isCocartesianEdge_nerveMap {a b : D} (u : a ⟶ b)
    (hu : IsStrongCocart P u) :
    IsCocartesianEdge (nerveMap P)
      (ComposableArrows.mk₁ u : (nerve D) _⦋1⦌) := by
  intro m κ tgt hκ comm
  obtain ⟨H, rfl⟩ := yonedaEquiv.symm.surjective tgt
  -- The square says that `P` carries the arrows of `κ` to those of `H`.
  have arrows : ∀ {r : ℕ} (s : (Λ[m + 2, 0] : SSet.{0}) _⦋r⦌) (i i' : Fin (r + 1))
      (hi : i ≤ i'), Arrow.mk (P.map (ar κ s i i' hi).hom) =
        Arrow.mk (H.map (homOfLE (stdSimplex.monotone_apply s.1 hi))) := fun s i i' hi =>
    congrArg (fun φ => Arrow.mk ((φ.app _ s : ComposableArrows E _).map (homOfLE hi))) comm.w
  have onVert : ∀ v, P.obj (V κ v) = H.obj v := fun v =>
    congrArg Arrow.left (arrows (vtx v) 0 0 le_rfl)
  have onEdge : ∀ v w hvw hc,
      Arrow.mk (P.map (A κ v w hvw hc)) = Arrow.mk (H.map (homOfLE hvw)) := by
    intro v w hvw hc
    exact (arrow_map P (ar_eq_A κ (edg v w hvw hc) 0 1 (Fin.zero_le 1) hc).symm).trans
      (arrows (edg v w hvw hc) 0 1 (Fin.zero_le 1))
  have free₀₁ : ∃ c, c ≠ 0 ∧ c ≠ (0 : Fin (m + 3)) ∧ c ≠ 1 :=
    ⟨2, two_ne_zero', two_ne_zero', fun bad => one_ne_two' bad.symm⟩
  -- The initial edge of the horn is `u`, hence coCartesian.
  have initial : IsStrongCocart P (A κ 0 1 (Fin.zero_le 1) free₀₁) := by
    refine hu.of_arrow ((ar_eq_A κ (edg 0 1 (Fin.zero_le 1) free₀₁) 0 1 (Fin.zero_le 1)
      free₀₁).symm.trans ?_)
    have sameEdge : horn.edge (m + 2) 0 0 1 (Fin.zero_le _) (by
        rw [Finset.insert_eq_of_mem
          (Finset.mem_insert_self _ _)]
        exact Finset.card_le_two.trans (by omega)) = edg 0 1 (Fin.zero_le 1) free₀₁ :=
      Subtype.ext (DFunLike.ext _ _ fun q => by
        fin_cases q <;> rfl)
    unfold ar
    rw [← sameEdge, hκ]
    rfl
  let θ : ∀ v, (1 : Fin (m + 3)) ≤ v → (P.obj (V κ 1) ⟶ P.obj (V κ v)) := fun v hv =>
    eqToHom (onVert 1) ≫ H.map (homOfLE hv) ≫ eqToHom (onVert v).symm
  have free : ∀ v : Fin (m + 3), ∃ c, c ≠ 0 ∧ c ≠ (0 : Fin (m + 3)) ∧ c ≠ v := fun v =>
    ⟨jOf v, jOf_ne_zero v, jOf_ne_zero v, jOf_ne v⟩
  -- Its universal property supplies the morphisms out of the vertex `1`.
  have factor : ∀ v (hv : (1 : Fin (m + 3)) ≤ v), ∃! t : V κ 1 ⟶ V κ v,
      A κ 0 1 (Fin.zero_le 1) free₀₁ ≫ t = A κ 0 v (Fin.zero_le v) (free v) ∧
        P.map t = θ v hv := by
    intro v hv
    refine initial _ _ (arrow_eq ?_)
    refine (arrow_comp _ _ _ _ (onEdge _ _ _ _) (arrow_conj _ _ _)).trans ?_
    refine Eq.trans ?_ (onEdge _ _ _ _).symm
    exact congrArg Arrow.mk (H.map_comp _ _).symm
  choose L hL using factor
  -- All morphisms of the filler: new ones out of `1`, those of the horn elsewhere.
  let W : ∀ v w : Fin (m + 3), v ≤ w → (V κ v ⟶ V κ w) := fun v w hvw =>
    if hv : v = 1 then eqToHom (congrArg (V κ) hv) ≫ L w (hv ▸ hvw) ≫ 𝟙 _
    else A κ v w hvw ⟨jOf w, jOf_ne_zero w, jOf_ne_of hv hvw, jOf_ne w⟩
  have W_one : ∀ w hw, W 1 w hw = L w hw := fun w hw => by
    simp only [W, dif_pos rfl, eqToHom_refl, Category.id_comp, Category.comp_id]
  have W_ne : ∀ v w hvw (hv : v ≠ 1), W v w hvw =
      A κ v w hvw ⟨jOf w, jOf_ne_zero w, jOf_ne_of hv hvw, jOf_ne w⟩ := fun v w hvw hv => by
    simp only [W, dif_neg hv]
  -- On edges already in the horn, nothing has changed.
  have W_eq_A : ∀ v w hvw (c : Fin (m + 3)) (c₀ : c ≠ 0) (cv : c ≠ v) (cw : c ≠ w),
      W v w hvw = A κ v w hvw ⟨c, c₀, cv, cw⟩ := by
    intro v w hvw c c₀ cv cw
    by_cases hv : v = 1
    · subst hv
      rw [W_one]
      refine ((hL w hvw).2 _ ⟨?_, ?_⟩).symm
      · exact A_comp κ 0 1 w (Fin.zero_le 1) hvw c c₀ c₀ cv cw
      · exact arrow_eq ((onEdge _ _ _ _).trans (arrow_conj _ _ _).symm)
    · rw [W_ne v w hvw hv]
  have W_over : ∀ v w hvw, Arrow.mk (P.map (W v w hvw)) = Arrow.mk (H.map (homOfLE hvw)) := by
    intro v w hvw
    by_cases hv : v = 1
    · subst hv
      rw [W_one, (hL w hvw).1.2, arrow_conj]
    · rw [W_ne v w hvw hv]
      exact onEdge _ _ _ _
  have fromZero : ∀ w z (hwz : w ≤ z), A κ 0 w (Fin.zero_le w) (free w) ≫ W w z hwz =
      A κ 0 z (Fin.zero_le z) (free z) := by
    intro w z hwz
    by_cases hw : w = 1
    · subst hw
      rw [W_one]
      exact (hL z hwz).1.1
    · rw [W_ne w z hwz hw]
      exact A_comp κ 0 w z _ hwz (jOf z) (jOf_ne_zero z) (jOf_ne_zero z) (jOf_ne_of hw hwz)
        (jOf_ne z)
  let S : ComposableArrows D (m + 2) :=
    { obj := V κ
      map := fun {v w} φ => W v w (leOfHom φ)
      map_id := fun v => by
        by_cases hv : v = 1
        · subst hv
          rw [W_one]
          refine ((hL 1 le_rfl).2 _ ⟨Category.comp_id _, ?_⟩).symm
          simp only [θ]
          erw [H.map_id]
          simp
        · rw [W_ne v v le_rfl hv]
          exact A_self κ v _
      map_comp := fun {v w z} φ ψ => by
        have hvw := leOfHom φ
        have hwz := leOfHom ψ
        by_cases hv : v = 1
        · subst hv
          rw [W_one, W_one]
          refine ((hL z _).2 _ ⟨?_, ?_⟩).symm
          · rw [← Category.assoc, (hL w hvw).1.1]
            exact fromZero w z hwz
          · refine arrow_eq ?_
            rw [Functor.map_comp]
            refine (arrow_comp _ _ (H.map (homOfLE hvw)) _ ?_ (W_over w z hwz)).trans ?_
            · rw [← W_one w hvw]
              exact W_over 1 w hvw
            · exact (congrArg Arrow.mk (H.map_comp _ _).symm).trans (arrow_conj _ _ _).symm
        · by_cases hw : w = 1
          · subst hw
            obtain rfl : v = 0 := eq_zero_of_le_one hv hvw
            rw [W_ne 0 z _ hv, W_ne 0 1 _ hv, W_one]
            exact (hL z hwz).1.1.symm
          · rw [W_ne v w hvw hv, W_ne w z hwz hw, W_ne v z _ hv]
            exact (A_comp κ v w z hvw hwz (jOf z) (jOf_ne_zero z) (jOf_ne_of hv (hvw.trans hwz))
              (jOf_ne_of hw hwz) (jOf_ne z)).symm }
  refine CommSq.HasLift.mk'
    (CommSq.LiftStruct.mk ((SSet.yonedaEquiv (X := nerve D) (n := ⦋m + 2⦌)).symm S) ?_ ?_)
  · -- The filler restricts to `κ` on the horn.
    ext Y s
    induction Y using Opposite.rec with | op Y => ?_
    obtain ⟨r⟩ := Y
    obtain ⟨c, c₀, avoid⟩ := (mem_horn_iff_notMem_range _ _).1 s.2
    change (_ : ComposableArrows D r) = _
    refine CategoryTheory.Functor.ext (fun i => (obj_eq κ s i).symm) (fun i i' φ => ?_)
    have cs : ∀ i, c ≠ s.1 i := fun i bad => avoid ⟨i, bad.symm⟩
    obtain ⟨_, _, same⟩ := (Arrow.mk_eq_mk_iff _ _).1 ((congrArg Arrow.mk
      (W_eq_A (s.1 i) (s.1 i') (stdSimplex.monotone_apply s.1 (leOfHom φ)) c c₀ (cs i)
        (cs i'))).trans (ar_eq_A κ s i i' (leOfHom φ) ⟨c, c₀, cs i, cs i'⟩).symm)
    exact same
  · -- The filler lies over `H`.
    apply SSet.yonedaEquiv.injective
    simp only [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    change (_ : ComposableArrows E (m + 2)) = _
    refine CategoryTheory.Functor.ext (fun v => onVert v) (fun v w φ => ?_)
    obtain ⟨_, _, same⟩ := (Arrow.mk_eq_mk_iff _ _).1 (W_over v w (leOfHom φ))
    exact same

end Lift

section Transfer

/-- The comparison map from `K` to its universe lift `ULift K`. -/
def up (K : SSet.{0}) :
    K ⟶ uliftFunctor.{0}.obj K where
  app _ := TypeCat.ofHom ULift.up

/-- The comparison map from the universe lift `ULift K` back to `K`. -/
def down (K : SSet.{0}) :
    uliftFunctor.{0}.obj K ⟶ K where
  app _ := TypeCat.ofHom ULift.down

theorem up_down (K : SSet.{0}) :
    up K ≫ down K = 𝟙 K := rfl

theorem down_up (K : SSet.{0}) :
    down K ≫ up K = 𝟙 _ := rfl

theorem isCocartesianEdge_comp_up {K L : SSet.{0}} (f : K ⟶ L) (a : K _⦋1⦌)
    (ha : IsCocartesianEdge f a) :
    IsCocartesianEdge (f ≫ up L) a := by
  intro n σ τ hσ sq
  have hw : σ ≫ f = Λ[n + 2, 0].ι ≫ τ ≫ down L := by
    calc σ ≫ f = (σ ≫ f ≫ up L) ≫ down L := by
          rw [Category.assoc, Category.assoc, up_down, Category.comp_id]
      _ = (Λ[n + 2, 0].ι ≫ τ) ≫ down L := by rw [sq.w]
      _ = Λ[n + 2, 0].ι ≫ τ ≫ down L := Category.assoc _ _ _
  obtain ⟨⟨l⟩⟩ := ha n σ (τ ≫ down L) hσ ⟨hw⟩
  have hr : l.l ≫ f ≫ up L = τ := by
    calc l.l ≫ f ≫ up L = (l.l ≫ f) ≫ up L := (Category.assoc _ _ _).symm
      _ = (τ ≫ down L) ≫ up L := by rw [l.fac_right]
      _ = τ := by rw [Category.assoc, down_up, Category.comp_id]
  exact CommSq.HasLift.mk' (CommSq.LiftStruct.mk l.l l.fac_left hr)

end Transfer

section Model

theorem list_eq {d : ℕ} {xs : List (Fin d)} (nd : xs.Nodup) (c : Fin d)
    (Q : Prop) [Decidable Q] (mem : ∀ i, i ∈ xs ↔ i = c ∧ Q) :
    xs = if Q then [c] else [] := by
  rcases xs with _ | ⟨a, _ | ⟨b, t⟩⟩
  · have hQ : ¬Q := fun hQ => absurd ((mem c).2 ⟨rfl, hQ⟩) (by simp)
    rw [if_neg hQ]
  · obtain ⟨ha, hQ⟩ := (mem a).1 (by simp)
    rw [if_pos hQ, ha]
  · have ha := ((mem a).1 (by simp)).1
    have hb := ((mem b).1 (by simp)).1
    rw [ha, hb] at nd
    simp at nd

/-- The pushforward of a family of integers: over each `k`, add up the labels in the ordered
fibre of `k`. -/
def push {a b : ℕ} (φ : Ass.Hom a b) (v : Fin a → ℤ) (k : Fin b) : ℤ :=
  ((φ.fibre k).map v).sum

/-- The functor `Assoc^⊗ → Set` sending `⟨n⟩` to `ℤⁿ` and acting on maps by summation over
ordered fibres. -/
def sumFunctor :
    Assoc ⥤ Type where
  obj n := Fin (show ℕ from n) → ℤ
  map f := TypeCat.ofHom (push f)
  map_id n := by
    ext v i
    change (([i] : List (Fin _)).map v).sum = v i
    simp
  map_comp f g := by
    ext v i
    change (((Ass.Hom.fibre g i).flatMap (Ass.Hom.fibre f)).map v).sum =
      ((Ass.Hom.fibre g i).map (push f v)).sum
    induction Ass.Hom.fibre g i with
    | nil => rfl
    | cons a t ih => simp [List.flatMap_cons, ih, push]

/-- The `LM`-monoid in `(Set, ×)` given by the additive monoid `ℤ` translating the set `ℤ`,
as a functor `LM^⊗ → Set`. -/
abbrev modF :
    LM ⥤ Type :=
  LM.toAss ⋙ sumFunctor

/-- The category of elements `O^⊗ = ∫ modF`: the action of `ℤ` on `ℤ`, seen as a discrete
left-tensored category. -/
abbrev Ob : Type := modF.Elements

/-- The structure functor from `O^⊗` to `Fin∗`. -/
abbrev PiF :
    Ob ⥤ FinPointed :=
  CategoryOfElements.π modF ⋙ LM.toAss ⋙ Ass.toFinPointed

/-- The morphism of `O^⊗` with source `(a, v)` that lies over `φ : a ⟶ b`. -/
abbrev eHom {a b : LM} (φ : a ⟶ b) (v : modF.obj a) :
    modF.elementsMk a v ⟶ modF.elementsMk b (modF.map φ v) :=
  CategoryOfElements.homMk _ _ φ rfl

end Model

section Morphism

/-- Two maps of `Assoc^⊗` with equal ordered fibres are equal. -/
theorem assHom_ext_fibre {r d : ℕ} {φ ψ : Ass.Hom r d}
    (hfib : φ.fibre = ψ.fibre) : φ = ψ := by
  have key : ∀ (x : Option (Fin r)) (a : Fin d),
      φ.toFinPointed.hom.toFun x = some a ↔ ψ.toFinPointed.hom.toFun x = some a := by
    intro x a
    cases x with
    | none =>
      exact ⟨fun w => (ψ.toFinPointed.hom.map_point.trans
          φ.toFinPointed.hom.map_point.symm).trans w,
        fun w => (φ.toFinPointed.hom.map_point.trans
          ψ.toFinPointed.hom.map_point.symm).trans w⟩
    | some i =>
      have hi : i ∈ φ.fibre a ↔ i ∈ ψ.fibre a := by rw [hfib]
      exact (φ.mem_fibre i a).symm.trans (hi.trans (ψ.mem_fibre i a))
  refine Ass.Hom.ext ?_ hfib
  ext x a
  exact key x a

/-- A based map `γ : ⟨1⟩ → ⟨d⟩` lifts to `Assoc^⊗`: its fibres have at most one point, so there
is nothing to order. -/
def assOfOne {d : ℕ} (γ : FinPointed.of 1 ⟶ FinPointed.of d) :
    Ass.Hom 1 d where
  toFinPointed := γ
  fibre j := if γ.hom.toFun (some 0) = some j then [0] else []
  nodup j := by
    split_ifs
    · exact List.nodup_singleton _
    · exact List.nodup_nil
  mem_fibre c j := by
    obtain rfl : c = 0 := Subsingleton.elim _ _
    split_ifs with hj <;> simp [hj]

theorem assOfOne_fibre {d : ℕ} (γ : FinPointed.of 1 ⟶ FinPointed.of d) (j : Fin d) :
    (assOfOne γ).fibre j = if γ.hom.toFun (some 0) = some j then [0] else [] :=
  rfl

/-- Every map of `Assoc^⊗` with source `⟨1⟩` arises from its based map through `assOfOne`. -/
theorem eq_assOfOne {n : ℕ} (f : Ass.Hom 1 n) : f = assOfOne f.toFinPointed := by
  refine assHom_ext_fibre (funext fun k => list_eq (f.nodup k) 0 _ fun i => ?_)
  rw [f.mem_fibre, Subsingleton.elim i 0]
  simp

/-- If `φ : ⟨r⟩ → ⟨1⟩` has fibre `[c]` and `ψ` lies over `φ` followed by `γ`, then each fibre
of `ψ` is `[c]` or empty, according to `γ`. -/
theorem fibre_of_comp {r d : ℕ} (φ : Ass.Hom r 1) (c : Fin r) (hφ : φ.fibre 0 = [c])
    (ψ : Ass.Hom r d) (γ : FinPointed.of 1 ⟶ FinPointed.of d)
    (hψ : φ.toFinPointed ≫ γ = ψ.toFinPointed) (j : Fin d) :
    ψ.fibre j = if γ.hom.toFun (some 0) = some j then [c] else [] := by
  have hin : ∀ i, φ.toFinPointed.hom.toFun (some i) = some 0 ↔ i = c := fun i =>
    (φ.mem_fibre i 0).symm.trans (by rw [hφ, List.mem_singleton])
  refine list_eq (ψ.nodup j) c _ fun i => ?_
  rw [ψ.mem_fibre, ← hψ]
  change γ.hom.toFun (φ.toFinPointed.hom.toFun (some i)) = some j ↔ _
  by_cases hi : i = c
  · have hs : φ.toFinPointed.hom.toFun (some i) = some 0 := (hin i).2 hi
    subst hi
    simp [hs]
  · have hn : φ.toFinPointed.hom.toFun (some i) = none := by
      cases hx : φ.toFinPointed.hom.toFun (some i) with
      | none => rfl
      | some e =>
        obtain rfl : e = 0 := Subsingleton.elim _ _
        exact absurd ((hin i).1 hx) hi
    rw [hn, γ.hom.map_point]
    simp [hi]

theorem modF_map_apply {a b : LM} (φ : a ⟶ b) (v : Fin a.n → ℤ) :
    modF.map φ v = push φ.toAss v :=
  rfl

/-- If a map to a single colour `κ` has fibre `[p]`, then `p` is coloured by `κ`. -/
theorem col_of_fibre {a : LM} {κ : LM.Color} (φ : a ⟶ LM.ofColor κ) (p : Fin a.n)
    (hφ : φ.toAss.fibre (0 : Fin 1) = [p]) : a.col p = κ := by
  obtain ⟨r, hr⟩ := φ.coloring (0 : Fin 1)
  rw [hφ] at hr
  change [a.col p] = List.replicate r .a ++ if κ = .m then [.m] else [] at hr
  cases κ <;> rcases r with _ | _ | r <;> simp_all [List.replicate_succ]

/-- In `∫ modF`, a map to a single colour whose fibre is one point is strongly coCartesian
for `PiF`. -/
theorem isStrongCocart_homMk {a : LM} (v : Fin a.n → ℤ) {κ : LM.Color}
    (φ : a ⟶ LM.ofColor κ) (p : Fin a.n) (hφ : φ.toAss.fibre (0 : Fin 1) = [p])
    (w : Fin 1 → ℤ) (hw : modF.map φ v = w) :
    IsStrongCocart PiF (CategoryOfElements.homMk (modF.elementsMk a v)
      (modF.elementsMk (LM.ofColor κ) w) φ hw) := by
  intro b ψ γ hγ
  revert hγ
  change FinPointed.of 1 ⟶ FinPointed.of b.1.n at γ
  intro hγ
  have hover : φ.toAss.toFinPointed ≫ γ = ψ.1.toAss.toFinPointed := hγ
  have fibψ : ∀ j : Fin b.1.n, ψ.1.toAss.fibre j =
      if γ.hom.toFun (some 0) = some j then [p] else [] :=
    fibre_of_comp φ.toAss p hφ ψ.1.toAss γ hover
  have fibγ : ∀ j : Fin b.1.n, (assOfOne γ).fibre j =
      if γ.hom.toFun (some 0) = some j then [0] else [] := fun _ => rfl
  have hcol := col_of_fibre φ p hφ
  -- the factorisation in `LM^⊗`
  let G : LM.ofColor κ ⟶ b.1 := ⟨assOfOne γ, fun j => by
    obtain ⟨r, hr⟩ := ψ.1.coloring j
    refine ⟨r, Eq.trans ?_ hr⟩
    change ((assOfOne γ).fibre j).map (fun _ => κ) = (ψ.1.toAss.fibre j).map a.col
    rw [fibγ, fibψ]
    split_ifs <;> simp [hcol]⟩
  -- it carries the label `w` to the label of `b`
  have labb : b.2 = push ψ.1.toAss v := ψ.2.symm
  have hwv : w 0 = v p := by
    rw [← hw, modF_map_apply]
    simp [push, hφ]
  refine ⟨CategoryOfElements.homMk _ _ G ?_, ⟨?_, rfl⟩, ?_⟩
  · change push (assOfOne γ) w = b.2
    rw [labb]
    funext j
    simp only [push]
    rw [fibγ, fibψ]
    split_ifs <;> simp [hwv]
  · refine CategoryOfElements.ext _ _ _ (LM.Hom.ext (assHom_ext_fibre (funext fun j => ?_)))
    change ((assOfOne γ).fibre j).flatMap φ.toAss.fibre = ψ.1.toAss.fibre j
    rw [fibγ, fibψ]
    split_ifs
    · change φ.toAss.fibre (0 : Fin 1) ++ [] = [p]
      rw [hφ, List.append_nil]
    · rfl
  · rintro u ⟨-, hu'⟩
    refine CategoryOfElements.ext _ _ _
      (LM.Hom.ext ?_)
    change u.1.toAss = assOfOne γ
    rw [eq_assOfOne u.1.toAss]
    congr 1

/-- The projection `q : N(∫ modF) → LM^⊗` exhibiting `ℤ`, with its translation action of `ℤ`,
as a discrete left-tensored category. -/
def qZ :
    nerve Ob ⟶ lmNerve.{0} :=
  nerveMap (CategoryOfElements.π modF) ≫ up (nerve LM)

theorem qZ_comp_lmProj :
    qZ ≫ lmProj.{0} = nerveMap PiF ≫ up (nerve FinPointed) :=
  rfl

/-- The object `(a, v)` as a vertex of `N(∫ modF)`. -/
abbrev vx (a : LM) (v : Fin a.n → ℤ) : (nerve Ob) _⦋0⦌ :=
  nerveEquiv.symm (modF.elementsMk a v)

theorem qZ_vx (a : LM) (v : Fin a.n → ℤ) :
    qZ.app _ (vx a v) = lmVertex a :=
  ULift.ext _ _ <| ComposableArrows.ext₀ rfl

theorem qZ_edgeMk {a b : Ob} (φ : a ⟶ b) :
    qZ.app _ (nerve.edgeMk φ).edge = lmEdge φ.1 :=
  ULift.ext _ _ (nerveMap_app_mk₁ (CategoryOfElements.π modF) φ)

theorem arrow_of_qZ {a b : Ob} (φ : a ⟶ b) {c d : LM} (ψ : c ⟶ d)
    (over : qZ.app _ (nerve.edgeMk φ).edge = lmEdge ψ) :
    Arrow.mk φ.1 = Arrow.mk ψ := by
  have same := (qZ_edgeMk φ).symm.trans over
  exact congrArg ComposableArrows.arrowEquiv (congrArg ULift.down same)

/-- The edge of `N(∫ modF)` from `(a, v)` to `(b, w)` lying over `φ`, where `w` is the
pushforward of `v`. -/
abbrev edα {a b : LM} (φ : a ⟶ b) (v : Fin a.n → ℤ) (w : Fin b.n → ℤ)
    (hw : push φ.toAss v = w) : Edge (vx a v) (vx b w) :=
  nerve.edgeMk (CategoryOfElements.homMk (modF.elementsMk a v) (modF.elementsMk b w) φ hw)

theorem inert_of_fibre {r : ℕ} (φ : Ass.Hom r 1) (p : Fin r) (hφ : φ.fibre 0 = [p]) :
    FinPointed.inert φ.toFinPointed := fun k => by
  obtain rfl : k = 0 := Subsingleton.elim _ _
  refine ⟨some p, (φ.mem_fibre p 0).1 (by simp [hφ]), fun y hy => ?_⟩
  cases y with
  | none => exact absurd (φ.toFinPointed.hom.map_point.symm.trans hy) (by simp)
  | some i =>
    have hm := (φ.mem_fibre i 0).2 hy
    rw [hφ] at hm
    rw [List.mem_singleton.1 hm]

/-- When `φ` maps to one colour with a one-point fibre, the edge `edα φ` is inert over `φ`. -/
theorem isInertOverLM_edα {a : LM} {κ : LM.Color} (φ : a ⟶ LM.ofColor κ) (p : Fin a.n)
    (hφ : φ.toAss.fibre (0 : Fin 1) = [p]) (v : Fin a.n → ℤ) (w : Fin 1 → ℤ)
    (hw : push φ.toAss v = w) : IsInertOverLM qZ φ (edα φ v w hw).edge := by
  refine ⟨qZ_edgeMk _, inert_of_fibre φ.toAss p hφ, ?_⟩
  rw [qZ_comp_lmProj]
  refine isCocartesianEdge_comp_up _ _ ?_
  exact isCocartesianEdge_nerveMap PiF _ (isStrongCocart_homMk v φ p hφ w hw)

theorem push_inertM (v : Fin 2 → ℤ) :
    push LM.inertM.toAss v = fun _ => v 1 := by
  funext i
  change ([(1 : Fin 2)].map v).sum = v 1
  simp

theorem push_act_one (v : Fin 2 → ℤ) :
    push (LM.act 1).toAss v = fun _ => v 0 + v 1 := by
  funext i
  change (((List.finRange 1).map Fin.castSucc ++ [Fin.last 1]).map v).sum = v 0 + v 1
  simp [List.finRange_succ]

theorem push_inertA (v : Fin 2 → ℤ) :
    push (LM.inertA 0).toAss v = fun _ => v 0 := by
  funext i
  change ([(0 : Fin 2)].map v).sum = v 0
  simp

end Morphism

section Functors

section Elements
variable {J : Type} [Category.{0} J] {Φ : J ⥤ Type}

theorem eqToHom_val' {x y : Φ.Elements} (hxy : x = y) :
    (eqToHom hxy).1 = eqToHom (congrArg Sigma.fst hxy) := by
  cases hxy
  rfl

theorem elem_eq {o x y : Φ.Elements} (f : o ⟶ x) (g : o ⟶ y) (base : x.1 = y.1)
    (comm : f.1 ≫ eqToHom base = g.1) : x = y := by
  obtain ⟨c, v⟩ := x
  obtain ⟨d, w⟩ := y
  obtain rfl : c = d := base
  simp only [eqToHom_refl, Category.comp_id] at comm
  have hv := f.2
  have hw := g.2
  rw [comm] at hv
  exact Functor.Elements.ext _ _ rfl (by simpa using hv.symm.trans hw)

theorem eqToHom_sandwich {w x y z : J} (f : x ⟶ y) (h₁ : w = x) (h₂ : y = z)
    (h₃ : z = y) (h₄ : w = x) :
    (eqToHom h₁ ≫ f ≫ eqToHom h₂) ≫ eqToHom h₃ = eqToHom h₄ ≫ f := by
  subst h₁
  subst h₂
  simp

/-- A simplex of `N(∫Φ)` is recovered from its first vertex together with its projection
to `N(J)`. -/
theorem simplex_eq {d : ℕ} (S T : ComposableArrows Φ.Elements d)
    (proj : S ⋙ CategoryOfElements.π Φ = T ⋙ CategoryOfElements.π Φ)
    (start : S.obj 0 = T.obj 0) : S = T := by
  have verts : ∀ i, S.obj i = T.obj i := by
    intro i
    refine elem_eq (S.map (homOfLE (Fin.zero_le i)))
      (eqToHom start ≫ T.map (homOfLE (Fin.zero_le i))) (Functor.congr_obj proj i) ?_
    have hi := Functor.congr_hom proj (homOfLE (Fin.zero_le i))
    simp only [Functor.comp_map] at hi
    change (S.map _).1 = _ at hi
    rw [hi, CategoryOfElements.comp_val, eqToHom_val']
    exact eqToHom_sandwich _ _ _ _ _
  refine CategoryTheory.Functor.ext verts fun i i' f =>
    (CategoryOfElements.π Φ).map_injective ?_
  have hf := Functor.congr_hom proj f
  simp only [Functor.comp_map] at hf
  rw [hf, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]

end Elements

/-- `ℤ` as a constant simplicial set. -/
abbrev constZ :
    SSet.{0} :=
  (Functor.const SimplexCategoryᵒᵖ).obj ℤ

/-- The totally degenerate `d`-simplex of `N(∫ modF)` on an object `x`. -/
def constSimplex (x : Ob) (d : SimplexCategoryᵒᵖ) : (nerve Ob).obj d :=
  (Functor.const _).obj x

/-- `C_κ`, the fibre of `qZ` at the colour `κ`. -/
abbrev fibZ (κ : LM.Color) : SSet.{0} :=
  fiber qZ (lmVertex (LM.ofColor κ))

theorem fibZ_obj_zero {κ : LM.Color} (d : SimplexCategoryᵒᵖ) (s : (fibZ κ).obj d) :
    (((pullback.fst _ _ : fibZ κ ⟶ _).app d s).obj 0).1 = LM.ofColor κ :=
  Functor.congr_obj (congrArg (fun ψ => (ψ.app d s).down) (pullback.condition (f := qZ)
    (g := const (X := Δ[0]) (lmVertex (LM.ofColor κ))))) 0

/-- The integer labelling an object that lies over a single colour. -/
def labOf (x : Ob) {κ : LM.Color} (hx : x.1 = LM.ofColor κ) : ℤ :=
  x.2 (Fin.cast (congrArg LM.n hx).symm (0 : Fin 1))

theorem eq_labOf (x : Ob) {κ : LM.Color} (hx : x.1 = LM.ofColor κ) :
    x = modF.elementsMk (LM.ofColor κ) fun _ => labOf x hx := by
  obtain ⟨y, v⟩ := x
  change y = _ at hx
  subst hx
  have hv : v = fun _ => v (0 : Fin 1) := funext fun (i : Fin 1) => by
    rw [Subsingleton.elim i 0]
  exact congrArg (modF.elementsMk (LM.ofColor κ)) hv

/-- The integer labelling a simplex of `C_κ`, read off at its first vertex. -/
def labFun {κ : LM.Color} (d : SimplexCategoryᵒᵖ) (s : (fibZ κ).obj d) : ℤ :=
  labOf _ (fibZ_obj_zero d s)

theorem fibZ_fst {κ : LM.Color} (d : SimplexCategoryᵒᵖ) (s : (fibZ κ).obj d) :
    (pullback.fst _ _ : fibZ κ ⟶ _).app d s =
      constSimplex (modF.elementsMk (LM.ofColor κ) fun _ => labFun d s) d := by
  have hsq := congrArg (fun ψ => (ψ.app d s).down) (pullback.condition (f := qZ)
    (g := const (X := Δ[0]) (lmVertex (LM.ofColor κ))))
  apply simplex_eq
  · exact hsq
  · exact eq_labOf _ _

/-- Taking labels sends `C_κ` to the constant simplicial set on `ℤ`; the fibre is discrete. -/
def labFib (κ : LM.Color) :
    fibZ κ ⟶ constZ where
  app d := TypeCat.ofHom (labFun d)
  naturality d d' θ := by
    ext s
    change labFun d' ((fibZ κ).map θ s) = labFun d s
    have key := fibZ_fst d' ((fibZ κ).map θ s)
    rw [NatTrans.naturality_apply, fibZ_fst d s] at key
    have hobj : (modF.elementsMk (LM.ofColor κ) fun _ => labFun d' ((fibZ κ).map θ s)) =
        modF.elementsMk (LM.ofColor κ) fun _ => labFun d s :=
      (congrArg (fun L : (nerve Ob).obj d' => L.obj 0) key).symm
    exact congrFun (eq_of_heq (Sigma.mk.inj hobj).2) (0 : Fin 1)

/-- The map `ℤ → N(∫ modF)` taking `z` to the simplices constant at `(κ, z)`. -/
def embZ (κ : LM.Color) :
    constZ ⟶ nerve Ob where
  app d := TypeCat.ofHom fun r => constSimplex (modF.elementsMk (LM.ofColor κ) fun _ => r) d

theorem embZ_qZ (κ : LM.Color) (K : SSet.{0}) (h : K ⟶ constZ) :
    (h ≫ embZ κ) ≫ qZ =
      const (stdSimplex.obj₀Equiv.symm 0) ≫ const (X := Δ[0]) (lmVertex (LM.ofColor κ)) := by
  rw [comp_const]
  ext d s
  rfl

/-- The map to the fibre `C_κ` determined by a `ℤ`-valued map. -/
def toFib (κ : LM.Color) {K : SSet.{0}} (h : K ⟶ constZ) :
    K ⟶ fibZ κ :=
  pullback.lift (h ≫ embZ κ)
    (const (stdSimplex.obj₀Equiv.symm 0)) (embZ_qZ κ K h)

theorem toFib_fst (κ : LM.Color) {K : SSet.{0}} (h : K ⟶ constZ) (s : K _⦋0⦌) :
    (pullback.fst _ _ : fibZ κ ⟶ _).app _ ((toFib κ h).app _ s) =
      vx (LM.ofColor κ) fun _ => h.app _ s := by
  have hfst : toFib κ h ≫ (pullback.fst _ _ : fibZ κ ⟶ _) = h ≫ embZ κ := by
    rw [toFib, pullback.lift_fst]
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hfst]
  exact ComposableArrows.ext₀ rfl

theorem fibZ_vertex {κ : LM.Color} (s : (fibZ κ) _⦋0⦌) :
    (pullback.fst _ _ : fibZ κ ⟶ _).app _ s =
      vx (LM.ofColor κ) fun _ => (labFib κ).app _ s := by
  refine (fibZ_fst _ s).trans ?_
  exact ComposableArrows.ext₀ rfl

end Functors

section Tensor

/-- The projection `∫ modF → LM^⊗` is a discrete opfibration, so all maps upstairs are strongly
coCartesian for it. -/
theorem isStrongCocart_π {a b : Ob} (φ : a ⟶ b) :
    IsStrongCocart (CategoryOfElements.π modF) φ := by
  intro c ψ γ hγ
  have hlabel : modF.map γ b.2 = c.2 := by
    have hφ : modF.map γ b.2 = modF.map γ (modF.map φ.1 a.2) := congrArg (modF.map γ) φ.2.symm
    have hcomp : modF.map (φ.1 ≫ γ) a.2 = modF.map γ (modF.map φ.1 a.2) :=
      FunctorToTypes.map_comp_apply modF φ.1 γ a.2
    have hψ : modF.map (φ.1 ≫ γ) a.2 = modF.map ψ.1 a.2 :=
      congrArg (fun ρ => modF.map ρ a.2) hγ
    exact (hφ.trans hcomp.symm).trans (hψ.trans ψ.2)
  refine ⟨⟨γ, hlabel⟩, ⟨CategoryOfElements.ext _ _ _ hγ, rfl⟩, ?_⟩
  rintro ρ ⟨-, hρ⟩
  exact CategoryOfElements.ext _ _ _ hρ

/-- All the edges `edα` are coCartesian with respect to `qZ`. -/
theorem isCocartesianEdge_edα {a b : LM} (φ : a ⟶ b) (v : Fin a.n → ℤ) (w : Fin b.n → ℤ)
    (hw : push φ.toAss v = w) : IsCocartesianEdge qZ (edα φ v w hw).edge :=
  isCocartesianEdge_comp_up _ _
    (isCocartesianEdge_nerveMap (CategoryOfElements.π modF) _ (isStrongCocart_π _))

/-- Translation by `r`, as an endomorphism of the constant simplicial set on `ℤ`. -/
def addZ (r : ℤ) :
    constZ ⟶ constZ where
  app _ := TypeCat.ofHom fun z : ℤ => r + z

/-- A family of objects `F : ℤ → ∫ modF`, viewed as a map `ℤ → N(∫ modF)` with constant
simplices as values. -/
def objZ (F : ℤ → Ob) :
    constZ ⟶ nerve Ob where
  app d := TypeCat.ofHom fun z => constSimplex (F z) d

/-- The homotopy `Δ¹ × ℤ → N(∫ modF)` which at `z` is the edge `eHom φ (v z)`. -/
def transfZ {a b : LM} (φ : a ⟶ b) (v : ℤ → modF.obj a) :
    Δ[1] ⊗ constZ ⟶ nerve Ob where
  app _ := TypeCat.ofHom fun s => (stdSimplex.objEquiv s.1).toOrderHom.monotone.functor ⋙
    ComposableArrows.mk₁ (eHom φ (v s.2))
  naturality _ _ _ := rfl

theorem mk₁_map_self {J : Type} [Category.{0} J] {x y : J} (f : x ⟶ y) (i : Fin 2)
    (e : i ⟶ i) :
    (ComposableArrows.mk₁ f).map e = 𝟙 _ := by
  obtain rfl : e = 𝟙 i := Subsingleton.elim _ _
  exact CategoryTheory.Functor.map_id _ i

theorem prodIntervalEnd_zero_transfZ {K : SSet.{0}} (h : K ⟶ constZ) {a b : LM} (φ : a ⟶ b)
    (v : ℤ → modF.obj a) :
    prodIntervalEnd K 0 ≫ (Δ[1] ◁ h) ≫ transfZ φ v =
      h ≫ objZ fun z => modF.elementsMk a (v z) := by
  ext d s
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => ?_)
  have hid := mk₁_map_self (eHom φ (v (h.app d s))) 0 (𝟙 0)
  exact hid.trans ((Category.id_comp _).trans (Category.id_comp _)).symm

theorem prodIntervalEnd_one_transfZ {K : SSet.{0}} (h : K ⟶ constZ) {a b : LM} (φ : a ⟶ b)
    (v : ℤ → modF.obj a) :
    prodIntervalEnd K 1 ≫ (Δ[1] ◁ h) ≫ transfZ φ v =
      h ≫ objZ fun z => modF.elementsMk b (modF.map φ (v z)) := by
  ext d s
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => ?_)
  have hid := mk₁_map_self (eHom φ (v (h.app d s))) 1 (𝟙 1)
  exact hid.trans ((Category.id_comp _).trans (Category.id_comp _)).symm

theorem transfZ_over {K : SSet.{0}} (h : K ⟶ constZ) {a b : LM} (φ : a ⟶ b)
    (v : ℤ → modF.obj a) :
    ((Δ[1] ◁ h) ≫ transfZ φ v) ≫ qZ =
      CartesianMonoidalCategory.fst _ _ ≫ SSet.yonedaEquiv.symm (lmEdge φ) := by
  ext d s
  have hproj : ComposableArrows.mk₁ (eHom φ (v (h.app d s.2))) ⋙ CategoryOfElements.π modF =
      ComposableArrows.mk₁ φ :=
    ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact ULift.ext _ _
    (congrArg (fun L => (stdSimplex.objEquiv s.1).toOrderHom.monotone.functor ⋙ L) hproj)

/-- For the action of `(ℤ, +)` on `ℤ` by translation and an object `A ∈ C_a = ℤ`, the functor
`A ⊗ •` on `C_m = ℤ` is `A + •` (Lurie, Higher Algebra, §4.2.3, the functor `C ⊗ •` of
Corollary 4.2.3.5). It is exhibited by the transformation `(A, z) → A + z` together with the inert
projections `(A, z) → A` and `(A, z) → z`. -/
def leftTensorZ (A : (lmAlgebraFiber qZ) _⦋0⦌) :
    LeftTensorFunctor qZ A where
  tensor := toFib .m (labFib .m ≫ addZ ((labFib .a).app _ A))
  isTensor := by
    let r := (labFib .a).app _ A
    let pair : ℤ → modF.obj (LM.tuple 1) := fun z => ![r, z]
    refine ⟨(Δ[1] ◁ labFib .m) ≫ transfZ (LM.act 1) pair,
      (Δ[1] ◁ labFib .m) ≫ transfZ (LM.inertA 0) pair,
      (Δ[1] ◁ labFib .m) ≫ transfZ LM.inertM pair,
      ⟨transfZ_over _ _ _,
        fun _ => isCocartesianEdge_edα _ _ _ rfl⟩,
      ⟨transfZ_over _ _ _,
        fun _ => (isInertOverLM_edα _ 0 rfl _ _ rfl).2⟩,
      ⟨transfZ_over _ _ _,
        fun _ => (isInertOverLM_edα _ 1 rfl _ _ rfl).2⟩,
      ?_, ?_, ?_, ?_, ?_⟩
    -- the three transformations start at the same map
    · iterate 2 rw [prodIntervalEnd_zero_transfZ]
    · iterate 2 rw [prodIntervalEnd_zero_transfZ]
    -- their ends are `A + z`, `A` and `z`
    · rw [prodIntervalEnd_one_transfZ]
      rw [toFib, pullback.lift_fst]
      ext d s
      exact congrArg (fun l => constSimplex (modF.elementsMk (LM.ofColor .m) l) d)
        (push_act_one _)
    · rw [prodIntervalEnd_one_transfZ]
      rw [fibZ_vertex A]
      ext d s
      exact (congrArg (fun l => constSimplex (modF.elementsMk (LM.ofColor .a) l) d)
        (push_inertA _)).trans rfl
    · rw [prodIntervalEnd_one_transfZ]
      ext d s
      exact (congrArg (fun l => constSimplex (modF.elementsMk (LM.ofColor .m) l) d)
        (push_inertM _)).trans (fibZ_fst d s).symm

/-- The map `K → ℤ` with the single value `r`. -/
def constAt (K : SSet.{0}) (r : ℤ) :
    K ⟶ constZ where
  app _ := TypeCat.ofHom fun _ => r

/-- The integer `1`, as an object of `C_a = ℤ`. -/
def oneA :
    (lmAlgebraFiber qZ) _⦋0⦌ :=
  (toFib .a (constAt Δ[0] 1)).app _
    (stdSimplex.obj₀Equiv.symm 0)

/-- The case `C = 1 ∈ C_a = ℤ` of the functor `C ⊗ •` (Lurie, Higher Algebra, §4.2.3,
Corollary 4.2.3.5): the generator `1` of `(ℤ, +)` acts on `ℤ` by the translation `1 + •`.
Catalogue: ht-def-operadic-colimit-diagram-4. -/
def leftTensorZOne :
    LeftTensorFunctor qZ oneA :=
  leftTensorZ oneA

/-- Two vertices `vx a v` and `vx a w` agree only when their labels do. -/
theorem vx_injective {a : LM} {v w : Fin a.n → ℤ} (hvw : vx a v = vx a w) :
    v = w := by
  have hel : modF.elementsMk a v = modF.elementsMk a w :=
    (nerveEquiv (C := Ob)).symm.injective hvw
  obtain ⟨-, hlab⟩ := Sigma.mk.inj hel
  exact eq_of_heq hlab

/-- The integer labelling an object of the fibre `C_κ`. -/
def lab (κ : LM.Color) (s : (fibZ κ) _⦋0⦌) : ℤ :=
  (labFib κ).app _ s

/-- On labels, the functor `1 ⊗ •` adds `1`. -/
theorem lab_leftTensorZOne (M : (lmModuleFiber qZ) _⦋0⦌) :
    lab .m (leftTensorZOne.tensor.app _ M) = 1 + lab .m M := by
  have hone : lab .a oneA = 1 :=
    congrFun (vx_injective
      ((fibZ_vertex oneA).symm.trans (toFib_fst .a (constAt Δ[0] 1) _))) (0 : Fin 1)
  have hadd : lab .a oneA + lab .m M = 1 + lab .m M := by rw [hone]
  have hvx := (fibZ_vertex (leftTensorZOne.tensor.app _ M)).symm.trans
    (toFib_fst .m (labFib .m ≫ addZ ((labFib .a).app _ oneA)) M)
  refine (congrFun (vx_injective hvx) (0 : Fin 1)).trans ?_
  exact hadd

end Tensor

end HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.LeftModule.Free

namespace SSet.LeftModuleFreeAlg

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

/-- The predicate `R` holds on every `d`-simplex of `largestWith K d R`. -/
theorem alg_of_mem_largestWith {K : SSet.{u}} {d : ℕ} {R : K _⦋d⦌ → Prop} {s : K _⦋d⦌}
    (hs : s ∈ (Subcomplex.largestWith K d R).obj (op ⦋d⦌)) :
    R s := by
  simp only [Set.mem_sUnion, Set.sSup_eq_sUnion, Subfunctor.sSup_obj,
    Subcomplex.largestWith] at hs
  rcases hs with ⟨_, ⟨B, hB, rfl⟩, hsB⟩
  exact hB s hsB

/-- A functor `G : K → E` over `B`, regarded as a vertex of `Fun_B(K, E)`. -/
def algVertexOfHom {K B E : SSet.{u}} {f : K ⟶ B} {q : E ⟶ B}
    (G : K ⟶ E) (hG : G ≫ q = f) :
    (relativeFunctorSpace f q) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (curry (fst K Δ[0] ≫ G)) (𝟙 _)
    (by
      rw [Category.id_comp, ← yonedaEquiv_symm_zero (yonedaEquiv _),
        Equiv.symm_apply_apply, ← curry_natural_right, Category.assoc, hG]))

/-- `toHom` recovers `G` from the vertex `algVertexOfHom G`. -/
theorem toHom_algVertexOfHom {K B E : SSet.{u}} {f : K ⟶ B} {q : E ⟶ B}
    (G : K ⟶ E) (hG : G ≫ q = f) :
    relativeFunctorSpace.toHom (algVertexOfHom G hG) = G := by
  rw [relativeFunctorSpace.toHom, homOfVertex, algVertexOfHom]
  rw [← yonedaEquiv_comp, Equiv.symm_apply_apply, pullback.lift_fst]
  rw [uncurry_curry, lift_fst_assoc, Category.id_comp]

/-- A criterion for `e` to fail to be `p`-coCartesian. It suffices to have a horn
`Λ[2, 0] → E` lying over a `2`-simplex of the base, with `e` as its edge `01`, whose image under
some `r : E → K` does not extend to `Δ[2]`. -/
theorem not_isCocartesianEdge_of_horn {E B K : SSet.{u}} (p : E ⟶ B) (r : E ⟶ K)
    (e : E _⦋1⦌) (h : (Λ[2, 0] : SSet.{u}) ⟶ E)
    (he : horn₂₀.ι₀₁ ≫ h = yonedaEquiv.symm e) (t : Δ[2] ⟶ B)
    (comm : CommSq h Λ[2, 0].ι p t)
    (hK : ¬ ∃ m : Δ[2] ⟶ K, h ≫ r = Λ[2, 0].ι ≫ m) :
    ¬ IsCocartesianEdge p e := by
  intro hcocart
  have hedge : horn.edge.{u} 2 0 0 1 (Fin.zero_le _) (by decide) = yonedaEquiv horn₂₀.ι₀₁ :=
    Subtype.ext
      (SSet.stdSimplex.ext _ _ (by decide))
  obtain ⟨⟨m, hm, -⟩⟩ := hcocart 0 h t
    (by rw [hedge, ← yonedaEquiv_comp, he, Equiv.apply_symm_apply]) comm
  refine hK ⟨m ≫ r, ?_⟩
  rw [← Category.assoc, hm]

/-- The map `Δ[1] → L` classifying `g e` is the one classifying `e`, followed by `g`. -/
theorem alg_yonedaEquiv_symm_app {K L : SSet.{u}} (g : K ⟶ L) (e : K _⦋1⦌) :
    yonedaEquiv.symm (g.app _ e) = yonedaEquiv.symm e ≫ g := by
  apply yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, yonedaEquiv_comp, Equiv.apply_symm_apply]

/-- The `2`-simplex `s₀₁₁` obtained by degenerating an edge `e`; its edges `01` and `02`
are both `e`. -/
def degenerate₂ {K : SSet.{u}} (e : K _⦋1⦌) :
    Δ[2] ⟶ K :=
  SSet.stdSimplex.map (SimplexCategory.σ 1) ≫ yonedaEquiv.symm e

/-- Restricting `degenerate₂ e` to the edge `01` gives back `e`. -/
theorem ι₀₁_degenerate₂ {K : SSet.{u}} (e : K _⦋1⦌) :
    horn₂₀.ι₀₁ ≫ Λ[2, 0].ι ≫ degenerate₂ e = yonedaEquiv.symm e := by
  have hsec : (horn₂₀.ι₀₁ ≫ Λ[2, 0].ι) ≫ SSet.stdSimplex.map (SimplexCategory.σ 1) =
      𝟙 (Δ[1] : SSet.{u}) :=
    yonedaEquiv.injective (SSet.stdSimplex.ext _ _ fun j => by fin_cases j <;> rfl)
  rw [degenerate₂, ← Category.assoc, ← Category.assoc, hsec, Category.id_comp]

/-- The form of `ι₀₁_degenerate₂` with a further map composed on the right. -/
theorem ι₀₁_degenerate₂_assoc {K L : SSet.{u}} (e : K _⦋1⦌) (h : K ⟶ L) :
    horn₂₀.ι₀₁ ≫ Λ[2, 0].ι ≫ degenerate₂ e ≫ h = yonedaEquiv.symm e ≫ h := by
  have he := congrArg (· ≫ h) (ι₀₁_degenerate₂ e)
  simpa only [Category.assoc] using he

/-- `largestWith K 0 R` contains each vertex for which `R` holds. -/
theorem alg_mem_largestWith_zero {K : SSet.{u}} {R : K _⦋0⦌ → Prop} {s : K _⦋0⦌}
    (hs : R s) :
    s ∈ (Subcomplex.largestWith K 0 R).obj (op ⦋0⦌) := by
  suffices hsub : Subcomplex.ofSimplex s ≤ Subcomplex.largestWith K 0 R from
    hsub _ (Subcomplex.mem_ofSimplex_obj s)
  refine le_sSup fun t ht => ?_
  rw [Subcomplex.mem_ofSimplex_obj_iff] at ht
  obtain ⟨b, rfl⟩ := ht
  obtain rfl : b = 𝟙 _ := Subsingleton.elim _ _
  simpa only [op_id, Functor.map_id_apply] using hs

/-- The edge `[1] → [0]` of `N(Δ)ᵒᵖ` given by the face `δ¹ : [0] → [1]`, `0 ↦ 0`. It is
inert. -/
def faceEdge :
    (nerve (AsSmall.{u} SimplexCategoryᵒᵖ)) _⦋1⦌ :=
  ComposableArrows.mk₁
    (AsSmall.up.map (SimplexCategory.δ (n := 0) 1).op)

/-- The edge of `N(Δ)ᵒᵖ` given by the identity of `[1]`. -/
def idEdge :
    (nerve (AsSmall.{u} SimplexCategoryᵒᵖ)) _⦋1⦌ :=
  ComposableArrows.mk₁
    (𝟙 (AsSmall.up.obj (op ⦋1⦌)))

/-- Inertness of `faceEdge`, since `δ¹ : [0] → [1]` includes the subinterval `{0}`. -/
theorem isInert_faceEdge :
    SimplexCategory.IsInert (AsSmall.down.map (faceEdge.{u}).hom).unop := by
  refine ⟨0, Nat.zero_le _, SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    (funext fun j => ?_))⟩
  obtain rfl : j = 0 := Fin.ext (Nat.lt_one_iff.1 j.2)
  rfl

/-- Both `faceEdge` and `idEdge` start at `[1]`. -/
theorem δ_one_comp_faceEdge_eq :
    stdSimplex.δ (1 : Fin 2) ≫ yonedaEquiv.symm faceEdge.{u} =
      stdSimplex.δ 1 ≫ yonedaEquiv.symm idEdge.{u} := by
  iterate 2 rw [stdSimplex.δ_comp_yonedaEquiv_symm]
  congr 1
  exact ComposableArrows.ext₀ rfl

/-- The horn `Λ[2, 0] → N(Δ)ᵒᵖ` glued from `faceEdge` on the edge `01` and `idEdge` on the
edge `02`. -/
def faceHorn :
    (Λ[2, 0] : SSet.{u}) ⟶ nerve (AsSmall.{u} SimplexCategoryᵒᵖ) :=
  horn₂₀.isPushout.desc (yonedaEquiv.symm faceEdge) (yonedaEquiv.symm idEdge)
    δ_one_comp_faceEdge_eq

/-- No `2`-simplex fills `faceHorn`. Its edges would factor the identity of `[1]` through
`[0]`, which is impossible for cardinality reasons. -/
theorem not_exists_fill_faceHorn :
    ¬ ∃ ρ : Δ[2] ⟶ nerve (AsSmall.{u} SimplexCategoryᵒᵖ), faceHorn = Λ[2, 0].ι ≫ ρ := by
  rintro ⟨ρ, hρ⟩
  -- Restrict the filler to the edges `01` and `02`.
  have hface := horn₂₀.isPushout.inl_desc (yonedaEquiv.symm faceEdge.{u})
    (yonedaEquiv.symm idEdge.{u}) δ_one_comp_faceEdge_eq
  have hid := horn₂₀.isPushout.inr_desc (yonedaEquiv.symm faceEdge.{u})
    (yonedaEquiv.symm idEdge.{u}) δ_one_comp_faceEdge_eq
  rw [← faceHorn, hρ, horn.ι_ι_assoc] at hface hid
  rcases yonedaEquiv.symm.surjective ρ with ⟨τ, rfl⟩
  rw [stdSimplex.δ_comp_yonedaEquiv_symm] at hface hid
  have eface := yonedaEquiv.symm.injective hface
  have eid := yonedaEquiv.symm.injective hid
  -- The vertices `1` and `2` of the filler are `[0]` and `[1]`.
  have len₁ : (unop (AsSmall.down.obj (τ.obj 1))).len = 0 :=
    congrArg (fun arr : ComposableArrows (AsSmall.{u} SimplexCategoryᵒᵖ) 1 =>
      (unop (AsSmall.down.obj (arr.obj 1))).len) eface
  have len₂ : (unop (AsSmall.down.obj (τ.obj 2))).len = 1 :=
    congrArg (fun arr : ComposableArrows (AsSmall.{u} SimplexCategoryᵒᵖ) 1 =>
      (unop (AsSmall.down.obj (arr.obj 1))).len) eid
  have h₀₁ : (0 : Fin 3) ≤ 1 := by decide
  have h₁₂ : (1 : Fin 3) ≤ 2 := by decide
  have h₀₂ : (0 : Fin 3) ≤ 2 := by decide
  -- The edge `02` is an identity up to transport, hence injective.
  have transport : ∀ (c d : AsSmall.{u} SimplexCategoryᵒᵖ) (φ : c ⟶ d)
      (hc : c = AsSmall.up.obj (op ⦋1⦌)) (hd : AsSmall.up.obj (op ⦋1⦌) = d),
      φ = eqToHom hc ≫ idEdge.{u}.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) ≫ eqToHom hd →
        Function.Injective (AsSmall.down.map φ).unop.toOrderHom := by
    rintro c d φ rfl rfl rfl
    intro i j hij
    exact hij
  have hedge := Functor.congr_hom eid (homOfLE (by decide : (0 : Fin 2) ≤ 1))
  have inj₀₂ : Function.Injective
      (AsSmall.down.map (τ.map (homOfLE h₀₂))).unop.toOrderHom :=
    transport _ _ _ _ _ hedge
  have factor : (AsSmall.down.map (τ.map (homOfLE h₀₂))).unop =
      (AsSmall.down.map (τ.map (homOfLE h₁₂))).unop ≫
        (AsSmall.down.map (τ.map (homOfLE h₀₁))).unop := by
    rw [← unop_comp]
    rw [← Functor.map_comp]
    exact congrArg (fun ψ => (AsSmall.down.map ψ).unop)
      (Functor.map_comp (τ : ComposableArrows (AsSmall.{u} SimplexCategoryᵒᵖ) 2)
        (homOfLE h₀₁) (homOfLE h₁₂))
  -- So its first factor `[1] → [0]` is injective too.
  have inj₁₂ : Function.Injective
      (AsSmall.down.map (τ.map (homOfLE h₁₂))).unop.toOrderHom := by
    intro i j hij
    apply inj₀₂
    rw [factor, SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
      Function.comp_apply]
    exact congrArg _ hij
  have hcard := Fintype.card_le_of_injective _ inj₁₂
  rw [Fintype.card_fin, Fintype.card_fin] at hcard
  omega

end SSet.LeftModuleFreeAlg

namespace SSet

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

variable {P : SSet.{u}}

/-- A functor over `Cut` is a vertex of `Alg_{A∞}(O_a)` exactly when it carries inert edges to
inert edges. This detects a wrong class of edges in the target (the active ones, or no condition).
Catalogue: ht-def-a-module. -/
theorem mem_lmAInfinityAlgebras_iff (r : P ⟶ lmNerve.{u})
    (w : (relativeFunctorSpace (deltaOpArrowEnd 1 ≫ lcutGammaNerve.{u}) r) _⦋0⦌) :
    w ∈ (lmAInfinityAlgebras r).obj (op ⦋0⦌) ↔
      ∀ a : (nerve (AsSmall.{u} SimplexCategoryᵒᵖ)) _⦋1⦌,
        SimplexCategory.IsInert (AsSmall.down.map a.hom).unop →
          IsInertOver (r ≫ lmProj) ((relativeFunctorSpace.toHom w).app _ a) := by
  refine ⟨fun hmem => ?_, fun hinert => ?_⟩
  · exact LeftModuleFreeAlg.alg_of_mem_largestWith hmem
  · exact LeftModuleFreeAlg.alg_mem_largestWith_zero hinert

/-- Not every functor over `Cut` belongs to `Alg_{A∞}(O_a)`. Take the projection
`LM^⊗ × N(Δ)ᵒᵖ → LM^⊗` and the functor `(Cut, id)`: the image of the inert edge `[1] → [0]` fails
to be coCartesian. This detects a target consisting of all functors over `Cut`.
Catalogue: ht-def-a-module. -/
theorem exists_not_mem_lmAInfinityAlgebras : ∃ (P : SSet.{u}) (r : P ⟶ lmNerve.{u})
    (w : (relativeFunctorSpace (deltaOpArrowEnd 1 ≫ lcutGammaNerve.{u}) r) _⦋0⦌),
    w ∉ (lmAInfinityAlgebras r).obj (op ⦋0⦌) := by
  refine ⟨lmNerve.{u} ⊗ nerve (AsSmall.{u} SimplexCategoryᵒᵖ),
    fst _ _,
    LeftModuleFreeAlg.algVertexOfHom (lift (deltaOpArrowEnd 1 ≫ lcutGammaNerve.{u}) (𝟙 _))
      (lift_fst _ _), fun hmem => ?_⟩
  have hinert := LeftModuleFreeAlg.alg_of_mem_largestWith hmem LeftModuleFreeAlg.faceEdge
    LeftModuleFreeAlg.isInert_faceEdge
  rw [LeftModuleFreeAlg.toHom_algVertexOfHom] at hinert
  -- The horn is degenerate in the first factor and `faceHorn` in the second.
  refine LeftModuleFreeAlg.not_isCocartesianEdge_of_horn (fst _ _ ≫ lmProj) (snd _ _) _
    (lift (Λ[2, 0].ι ≫ LeftModuleFreeAlg.degenerate₂
      ((deltaOpArrowEnd 1 ≫ lcutGammaNerve.{u}).app _ LeftModuleFreeAlg.faceEdge))
      LeftModuleFreeAlg.faceHorn) ?_ _ ⟨by rw [lift_fst_assoc, Category.assoc]⟩ ?_ hinert.2
  · rw [LeftModuleFreeAlg.alg_yonedaEquiv_symm_app, comp_lift, comp_lift, Category.comp_id]
    apply @CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, lift_fst, LeftModuleFreeAlg.ι₀₁_degenerate₂,
        LeftModuleFreeAlg.alg_yonedaEquiv_symm_app]
    · rw [lift_snd, lift_snd, LeftModuleFreeAlg.faceHorn, horn₂₀.isPushout.inl_desc]
  · rintro ⟨filler, hfill⟩
    exact LeftModuleFreeAlg.not_exists_fill_faceHorn ⟨filler, by rw [← hfill, lift_snd]⟩

/-- Including `Alg_{A∞}(O_a)` into `Fun(N(Δ)ᵒᵖ, O^⊗)` after the corestricted forgetful functor
`LMod_{A∞}(M) → Alg_{A∞}(O_a)` gives back the forgetful functor, that is, restriction to
`N(Δ)ᵒᵖ × {1}`. This detects a different corestricted map.
Catalogue: ht-def-a-module. -/
theorem aInfinityModuleForgetAlg_comp (r : P ⟶ lmNerve.{u}) :
    aInfinityModuleForgetAlg r ≫
        (lmAInfinityAlgebras r).ι ≫ pullback.fst _ _ =
      aInfinityModuleForget r := by
  change (aInfinityModules r).ι ≫ pullback.lift _ _ _ ≫ pullback.fst _ _ = _
  rw [pullback.lift_fst]
  rfl

variable {E : SSet.{u}}

/-- A section of `lcutPlanarOperad g` is a vertex of `Alg_{A∞}(C)` exactly when it carries inert
edges to inert edges, meaning coCartesian edges over inert ones. This detects a wrong class of
edges in the target (without the coCartesian condition, or without any).
Catalogue: ht-def-weakly-enriched-over-a-planar-operad-left-tensored-over-an-a. -/
theorem mem_lcutAInfinityAlgebras_iff (g : E ⟶ deltaOpArrowNerve.{u})
    (w : (relativeFunctorSpace
      (𝟙 (nerve (AsSmall.{u} SimplexCategoryᵒᵖ))) (lcutPlanarOperad g)) _⦋0⦌) :
    w ∈ (lcutAInfinityAlgebras g).obj (op ⦋0⦌) ↔
      ∀ a : (nerve (AsSmall.{u} SimplexCategoryᵒᵖ)) _⦋1⦌,
        SimplexCategory.IsInert (AsSmall.down.map a.hom).unop →
          SimplexCategory.IsInert (AsSmall.down.map
            ((lcutPlanarOperad g).app _ ((relativeFunctorSpace.toHom w).app _ a)).hom).unop ∧
          IsCocartesianEdge (lcutPlanarOperad g) ((relativeFunctorSpace.toHom w).app _ a) := by
  refine ⟨fun hmem => ?_, fun hinert => ?_⟩
  · exact LeftModuleFreeAlg.alg_of_mem_largestWith hmem
  · exact LeftModuleFreeAlg.alg_mem_largestWith_zero hinert

/-- Not every section of `lcutPlanarOperad g` belongs to `Alg_{A∞}(C)`, for a suitable `g` (which
is not fibrous). Take `g = fst : (N(Δ)ᵒᵖ × Δ¹) × N(Δ)ᵒᵖ → N(Δ)ᵒᵖ × Δ¹` and the section `(id, id)`:
the image of the inert edge `[1] → [0]` fails to be coCartesian. This detects a target consisting
of all sections.
Catalogue: ht-def-weakly-enriched-over-a-planar-operad-left-tensored-over-an-a. -/
theorem exists_not_mem_lcutAInfinityAlgebras : ∃ (E : SSet.{u}) (g : E ⟶ deltaOpArrowNerve.{u})
    (w : (relativeFunctorSpace
      (𝟙 (nerve (AsSmall.{u} SimplexCategoryᵒᵖ))) (lcutPlanarOperad g)) _⦋0⦌),
    w ∉ (lcutAInfinityAlgebras g).obj (op ⦋0⦌) := by
  refine ⟨deltaOpArrowNerve.{u} ⊗ nerve (AsSmall.{u} SimplexCategoryᵒᵖ),
    fst _ _,
    LeftModuleFreeAlg.algVertexOfHom (pullback.lift (lift (deltaOpArrowEnd 1) (𝟙 _)) (𝟙 _)
      (by rw [lift_fst, Category.id_comp])) (pullback.lift_snd _ _ _), fun hmem => ?_⟩
  have hinert := LeftModuleFreeAlg.alg_of_mem_largestWith hmem LeftModuleFreeAlg.faceEdge
    LeftModuleFreeAlg.isInert_faceEdge
  beta_reduce at hinert
  erw [LeftModuleFreeAlg.toHom_algVertexOfHom] at hinert
  -- Only the free factor `N(Δ)ᵒᵖ` sees `faceHorn`; the other coordinates are degenerate.
  refine LeftModuleFreeAlg.not_isCocartesianEdge_of_horn (lcutPlanarOperad _)
    (pullback.fst _ _ ≫ snd _ _) _
    (pullback.lift (lift (Λ[2, 0].ι ≫
      LeftModuleFreeAlg.degenerate₂ LeftModuleFreeAlg.faceEdge ≫
      deltaOpArrowEnd 1) LeftModuleFreeAlg.faceHorn)
      (Λ[2, 0].ι ≫ LeftModuleFreeAlg.degenerate₂ LeftModuleFreeAlg.faceEdge)
      (by rw [lift_fst]; refine (Category.assoc _ _ _).symm)) ?_
    (LeftModuleFreeAlg.degenerate₂ LeftModuleFreeAlg.faceEdge)
    ⟨pullback.lift_snd _ _ _⟩ ?_ hinert.2
  · rw [LeftModuleFreeAlg.alg_yonedaEquiv_symm_app]
    apply pullback.hom_ext
    · simp only [comp_lift, pullback.lift_fst, Category.assoc, Category.comp_id]
      apply @CartesianMonoidalCategory.hom_ext
      · simp only [lift_fst, LeftModuleFreeAlg.ι₀₁_degenerate₂_assoc]
      · simp only [lift_snd, LeftModuleFreeAlg.faceHorn, horn₂₀.isPushout.inl_desc]
    · simp only [Category.comp_id, Category.assoc, pullback.lift_snd,
        LeftModuleFreeAlg.ι₀₁_degenerate₂]
  · rintro ⟨filler, hfill⟩
    exact LeftModuleFreeAlg.not_exists_fill_faceHorn ⟨filler, by
      rw [← hfill, ← Category.assoc, pullback.lift_fst, lift_snd]⟩

/-- Following the corestricted forgetful functor `LMod_{A∞}(M) → Alg_{A∞}(C)` by the projection
`M ×_{Δ¹} {1} → M` gives back the forgetful functor, that is, restriction to `N(Δ)ᵒᵖ × {1}`. This
detects a different corestricted map.
Catalogue: ht-def-weakly-enriched-over-a-planar-operad-left-tensored-over-an-a. -/
theorem lcutAInfinityModuleForgetAlg_comp (g : E ⟶ deltaOpArrowNerve.{u}) :
    lcutAInfinityModuleForgetAlg g ≫
        (lcutAInfinityAlgebras g).ι ≫
          pullback.fst _ _ ≫ (ihom _).map (pullback.fst g (deltaOpArrowEnd 1)) =
      lcutAInfinityModuleForget g := by
  change (lcutAInfinityModules g).ι ≫ pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ _ = _
  rw [pullback.lift_fst_assoc, ← curry_natural_right,
    pullback.lift_fst, curry_uncurry]
  rfl

end SSet

end

end

end
