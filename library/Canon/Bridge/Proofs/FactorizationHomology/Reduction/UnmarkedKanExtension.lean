/-
The left Kan extension from marked discs at the surfaces without marks.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.RangeOver
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedUnderlying
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.UnderlyingMap

/-!
# Left Kan extensions at surfaces without marks

An edge of `Mkd2Op` into a surface without marks starts at a surface without marks, and the
simplices on surfaces without marks are those of surfaces. So a left Kan extension from marked
discs at a surface without marks restricts to one from disks.

## Main definitions

* `FactorizationHomology.Bridge.unmarkedUnderlying`: surfaces in the underlying ∞-category of
  marked surfaces.

## Main results

* `FactorizationHomology.Bridge.exists_unmarkedNerveMap_eq`.
* `FactorizationHomology.Bridge.isLeftKanExtendedAt_unmarked`.
* `FactorizationHomology.Bridge.isLeftKanExtendedFromDisk2_unmarked`.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open MarkedPointSurface

/-- A cocone takes its values in the objects from which there is an edge to its tip. -/
theorem range_le_of_edges {K W : SSet.{w}} {x : W _⦋0⦌} (c : K ⊗ Δ[1] ⟶ W)
    (hc : ι₁ ≫ c = const x)
    {T : Set (W _⦋0⦌)} (hT : ∀ e : W _⦋1⦌, W.δ 0 e = x → W.δ 1 e ∈ T) :
    SSet.Subcomplex.range c ≤ fullSubcomplex W T := by
  refine range_le_fullSubcomplex _ fun z => ?_
  obtain ⟨k, i⟩ := z
  let ε : (K ⊗ Δ[1] : SSet.{w}) _⦋1⦌ :=
    (K.σ 0 k, stdSimplex.objEquiv.symm
      (SimplexCategory.mkOfLe ((stdSimplex.objEquiv i).toOrderHom 0) 1 (Fin.le_last _)))
  have h0 : (K ⊗ Δ[1] : SSet.{w}).δ 0 ε = (k, stdSimplex.obj₀Equiv.symm 1) := by
    refine Prod.ext (SSet.δ_comp_σ_self_apply (0 : Fin 1) k) (stdSimplex.obj₀Equiv.injective ?_)
    rfl
  have h1 : (K ⊗ Δ[1] : SSet.{w}).δ 1 ε = (k, i) := by
    refine Prod.ext (SSet.δ_comp_σ_succ_apply (0 : Fin 1) k) (stdSimplex.obj₀Equiv.injective ?_)
    rfl
  refine Set.mem_of_eq_of_mem
    ((congrArg (c.app _) h1).symm.trans (SSet.δ_naturality_apply c 1 ε)) (hT _ ?_)
  refine ((SSet.δ_naturality_apply c 0 ε).symm.trans (congrArg (c.app _) h0)).trans ?_
  refine Eq.trans ?_ ((congrArg (fun g : K ⟶ W => g.app _ k) hc).trans (by simp))
  exact congrArg (c.app _) (Prod.ext rfl (stdSimplex.obj₀Equiv.injective rfl))

theorem unmarked_comp_proj :
    Mkd2Op.unmarked.{w + 1} ≫ (Mkd2Op.{w + 1}).2 = (Mfld2Op.{w + 1} false).2 := by
  ext Δ x
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun a b h => heq_of_eq ?_
  let F := (CoherentNerve.underlying x).map
    (CoherentNerve.edgePath (⟨a⟩ : ULift.{w + 1} _) ⟨b⟩ h.le)
  change Fam.Hom.index ((famFunctor (U' := MarkedPointSurface.forget.{w + 1})
      (hC' := MarkedPointSurface.continuous_comp.{w + 1})
      (hC := Surface.continuous_comp.{w + 1} false) unmarkedFunctor).map F) = Fam.Hom.index F
  funext i
  change Sum.elim _ _ (mapComponent (U' := MarkedPointSurface.forget.{w + 1})
    (hC' := MarkedPointSurface.continuous_comp.{w + 1})
    (hC := Surface.continuous_comp.{w + 1} false) unmarkedFunctor (F.1 i)) = Sum.elim _ _ (F.1 i)
  rcases F.1 i with c | ⟨j, f⟩ <;> rfl

theorem unmarked_surface_eq {X : MarkedPointSurface.{w + 1}} (h : X.marks = ∅) :
    unmarked X.surface = X := by
  obtain ⟨S, m, _⟩ := X
  obtain rfl : m = ∅ := h
  rfl

/-- A union of discs without marks is a union of disks. -/
theorem isDiskUnion_unmarked_iff (S : Surface.{w + 1} false) :
    (unmarked S).IsDiskUnion ↔ S.IsDiskUnion false := by
  constructor
  · rintro ⟨n, P, φ, hP, hd, hc⟩
    have hP' : ∀ a, P a = MarkedPointSurface.plane := fun a => by
      refine (hP a).resolve_right fun e => ?_
      have h : ∀ p, p ∉ (P a).marks := fun p hp => Finset.notMem_empty _ (((φ a).2 p).2 hp)
      rw [e] at h
      exact h _ (Finset.mem_singleton_self _)
    obtain rfl : P = fun _ => MarkedPointSurface.plane := funext hP'
    exact ⟨n, fun _ => ∅, fun a => (φ a).1, fun _ => Finset.mem_singleton_self _,
      fun _ => trivial, hd, hc⟩
  · rintro ⟨n, σ, φ, hσ, -, hd, hc⟩
    obtain rfl : σ = fun _ => ∅ := funext fun a => Finset.mem_singleton.1 (hσ a)
    exact ⟨n, fun _ => MarkedPointSurface.plane, fun a => unmarkedFunctor.map (φ a),
      fun _ => Or.inl rfl, hd, hc⟩

/-- Surfaces in the underlying ∞-category of marked surfaces. -/
def unmarkedUnderlying : (underlying (Mfld2Op.{w + 1} false).2 : SSet.{w + 2}) ⟶
    (underlying (Mkd2Op.{w + 1}).2 : SSet.{w + 2}) :=
  underlyingMap Mkd2Op.unmarked unmarked_comp_proj

theorem injective_unmarked_famFunctor_obj :
    Function.Injective (famFunctor (U' := MarkedPointSurface.forget.{w + 1})
      (hC' := MarkedPointSurface.continuous_comp.{w + 1})
      (hC := Surface.continuous_comp.{w + 1} false) unmarkedFunctor).obj := by
  rintro ⟨n, φ⟩ ⟨n', φ'⟩ h
  obtain ⟨rfl, h⟩ := Sigma.mk.inj h
  exact congrArg (Sigma.mk n) (funext fun i =>
    congrArg MarkedPointSurface.surface (congrFun (eq_of_heq h) i))

theorem injective_unmarked_famFunctor_map
    (A B : Fam (unmarkedFunctor.{w + 1} ⋙ MarkedPointSurface.forget.{w + 1})
      (Surface.continuous_comp.{w + 1} false)) :
    Function.Injective fun F : A ⟶ B =>
      (famFunctor (hC' := MarkedPointSurface.continuous_comp.{w + 1}) unmarkedFunctor).map F := by
  refine fun F G h => Subtype.ext (funext fun i => ?_)
  have hi := congrFun (congrArg Subtype.val h) i
  change mapComponent (hC' := MarkedPointSurface.continuous_comp.{w + 1})
    unmarkedFunctor (F.1 i) = mapComponent (hC' := MarkedPointSurface.continuous_comp.{w + 1})
      unmarkedFunctor (G.1 i) at hi
  revert hi
  rcases F.1 i with a | ⟨a, f⟩ <;> rcases G.1 i with b | ⟨b, g⟩ <;> intro hi
  · rfl
  · exact absurd hi (by simp [mapComponent])
  · exact absurd hi (by simp [mapComponent])
  · obtain ⟨rfl, he⟩ := Sigma.mk.inj (Sum.inr.inj hi)
    rw [show f = g from congrArg Subtype.val (eq_of_heq he)]

theorem injective_unmarked_simplices
    (A B : Fam (unmarkedFunctor.{w + 1} ⋙ MarkedPointSurface.forget.{w + 1})
      (Surface.continuous_comp.{w + 1} false)) (L : SimplexCategoryᵒᵖ) :
    Function.Injective ((TopCat.toSSet.map (TopCat.ofHom
      ⟨_, continuous_famFunctor_map (hC' := MarkedPointSurface.continuous_comp.{w + 1})
        unmarkedFunctor continuous_unmarkedFunctor_map A B⟩)).app L) := by
  intro x y h
  refine (TopCat.toSSetObjEquiv _ L).injective (ContinuousMap.ext fun t => ?_)
  exact injective_unmarked_famFunctor_map A B
    (congrArg (fun z => TopCat.toSSetObjEquiv _ L z t) h)

/-- A continuous family of morphisms between families without marks is one of morphisms of
families of surfaces. -/
theorem exists_unmarked_simplex
    (A B : Fam (unmarkedFunctor.{w + 1} ⋙ MarkedPointSurface.forget.{w + 1})
      (Surface.continuous_comp.{w + 1} false)) (L : SimplexCategoryᵒᵖ)
    (g : (SimplicialCategory.sHom
      ((famFunctor (hC' := MarkedPointSurface.continuous_comp.{w + 1}) unmarkedFunctor).obj A)
      ((famFunctor (hC' := MarkedPointSurface.continuous_comp.{w + 1}) unmarkedFunctor).obj B)).obj
        L) :
    ∃ f, (TopCat.toSSet.map (TopCat.ofHom
      ⟨_, continuous_famFunctor_map (hC' := MarkedPointSurface.continuous_comp.{w + 1})
        unmarkedFunctor continuous_unmarkedFunctor_map A B⟩)).app L f = g := by
  let c : ∀ i, Fam.Component (hC := MarkedPointSurface.continuous_comp.{w + 1})
      (U := MarkedPointSurface.forget.{w + 1})
      ((famFunctor unmarkedFunctor).obj A) ((famFunctor unmarkedFunctor).obj B) i →
      Fam.Component A B i := fun i => Sum.map id (Sigma.map id fun _ f => f.1)
  have hc : ∀ i, Continuous (c i) := fun i =>
    continuous_id.sumMap (Continuous.sigma_map fun j => continuous_subtype_val)
  have hcc : ∀ (i : Fin A.1) y, mapComponent (hC' := MarkedPointSurface.continuous_comp.{w + 1})
      unmarkedFunctor (c i y) = y := fun i y => by
    rcases y with y | ⟨j, f⟩ <;> rfl
  have hh : ∀ F : (famFunctor (hC' := MarkedPointSurface.continuous_comp.{w + 1})
      unmarkedFunctor).obj A ⟶ (famFunctor unmarkedFunctor).obj B,
      Fam.IsHom (X := A) (Y := B) fun i => c i (F.1 i) := fun F =>
    ⟨fun i j f h => F.2.1 i j (unmarkedFunctor.map f) ((hcc i _).symm.trans (congrArg _ h)),
      fun i i' j f f' hii' h h' => F.2.2 i i' j (unmarkedFunctor.map f) (unmarkedFunctor.map f')
        hii' ((hcc i _).symm.trans (congrArg _ h)) ((hcc i' _).symm.trans (congrArg _ h'))⟩
  refine ⟨(TopCat.toSSetObjEquiv _ L).symm ⟨fun t => ⟨fun i => c i ((Fam.simplexMap g t).1 i),
    hh (Fam.simplexMap g t)⟩, ?_⟩, ?_⟩
  · exact Continuous.subtype_mk (continuous_pi fun i => (hc i).comp ((continuous_apply i).comp
      (continuous_subtype_val.comp (Fam.simplexMap g).continuous))) _
  · refine (TopCat.toSSetObjEquiv _ L).injective (ContinuousMap.ext fun t => ?_)
    exact Subtype.ext (funext fun i => hcc i ((Fam.simplexMap g t).1 i))

/-- A simplex on families without marks comes from the surfaces. -/
theorem exists_unmarkedNerveMap_eq {Δ : SimplexCategoryᵒᵖ}
    (τ : (OperadicNerve MarkedPointSurface.forget.{w + 1}
      MarkedPointSurface.continuous_comp).obj Δ)
    (h : ∀ a i, ((τ.obj a).2 i).marks = ∅) :
    ∃ σ, Mkd2Op.unmarkedNerveMap.app Δ σ = τ :=
  CoherentNerve.exists_mapOfEnriched_eq _ injective_unmarked_simplices τ
    (fun a => ⟨(τ.obj ⟨⟨a⟩⟩).1, fun i => ((τ.obj ⟨⟨a⟩⟩).2 i).surface⟩)
    (fun _ => congrArg (Sigma.mk _) (funext fun i => unmarked_surface_eq (h _ i)))
    fun _ _ L _ => exists_unmarked_simplex _ _ L _

/-- The objects of the underlying ∞-category without marks. -/
abbrev unmarkedVertices : Set ((underlying (Mkd2Op.{w + 1}).2 : SSet.{w + 2}) _⦋0⦌) :=
  {x | ∀ i, ((family x.1.1).2 i).marks = ∅}

/-- An edge into a surface without marks starts at one. -/
theorem mem_unmarkedVertices_of_edge (e : (underlying (Mkd2Op.{w + 1}).2 : SSet.{w + 2}) _⦋1⦌)
    {S : Surface.{w + 1} false}
    (h : (underlying (Mkd2Op.{w + 1}).2 : SSet.{w + 2}).δ 0 e = Mkd2Op.vertex (unmarked S)) :
    (underlying (Mkd2Op.{w + 1}).2 : SSet.{w + 2}).δ 1 e ∈ unmarkedVertices := by
  let ε : (underlying (proj MarkedPointSurface.forget.{w + 1}
      MarkedPointSurface.continuous_comp) : SSet.{w + 2}) _⦋1⦌ := ⟨e.1.1, e.2⟩
  have hinj : ∀ ⦃X Y : MarkedPointSurface.{w + 1}⦄ (f : X ⟶ Y),
      Function.Injective (MarkedPointSurface.forget.map f) := fun {_ _} f =>
    injective_markedForget_map f
  obtain ⟨N, g, hg⟩ := exists_eq_ofNerveUnderlying_app_mk₁ hinj ε (unmarked S)
    (congrArg (fun z => z.1.1) h)
  have hN : (OperadicNerve _ _).δ 1 e.1.1 = vertex (Fam.singleObj _ _ N) :=
    (congrArg (fun z => (OperadicNerve _ _).δ 1 z.1) hg).trans
      ((congrArg ((OperadicNerve _ _).δ 1) (ofNerveUnderlying_app_mk₁ hinj g)).trans
        (δ_one_edge _))
  intro i
  have hi : ∀ X : Families.{w + 1}, X = Fam.singleObj MarkedPointSurface.forget
      MarkedPointSurface.continuous_comp N → ∀ j, (X.2 j).marks = ∅ := by
    rintro X rfl j
    exact Finset.eq_empty_of_forall_notMem fun q hq => Finset.notMem_empty _ ((g.2 q).2 hq)
  exact hi _ (congrArg family hN) i

theorem unmarkedUnderlying_vertex (S : Surface.{w + 1} false) :
    unmarkedUnderlying.app _ (Mfld2Op.vertex S) = Mkd2Op.vertex (unmarked S) :=
  Subtype.ext (Subtype.ext (CoherentNerve.vertex_ext rfl))

/-- The cocone of a part over a surface without marks takes its values at such surfaces. -/
theorem range_subcomplexOverCocone_le (S : Surface.{w + 1} false) :
    SSet.Subcomplex.range
        (subcomplexOverCocone (Mkd2Op.{w + 1}).2 Disk2MkdOp (Mkd2Op.vertex (unmarked S))) ≤
      fullSubcomplex _ unmarkedVertices :=
  range_le_of_edges _ (ι₁_subcomplexOverCocone _ _ _) fun e he => mem_unmarkedVertices_of_edge e he

instance mono_unmarkedUnderlying : Mono unmarkedUnderlying.{w} := by
  refine (NatTrans.mono_iff_mono_app _).2 fun Δ => (mono_iff_injective _).2 fun x y h =>
    Subtype.ext ?_
  exact CoherentNerve.mapOfEnriched_app_injective _ injective_unmarked_famFunctor_obj
    injective_unmarked_simplices Δ (congrArg (fun z => z.1.1) h)

/-- The simplices on surfaces without marks come from surfaces. -/
theorem exists_unmarkedUnderlying_eq {Δ : SimplexCategoryᵒᵖ}
    (τ : (underlying (Mkd2Op.{w + 1}).2 : SSet.{w + 2}).obj Δ)
    (h : τ ∈ (fullSubcomplex _ unmarkedVertices).obj Δ) :
    ∃ σ, unmarkedUnderlying.app Δ σ = τ := by
  obtain ⟨σ, hσ⟩ := exists_unmarkedNerveMap_eq τ.1.1
    (fun a i => h (SimplexCategory.const ⦋0⦌ Δ.unop a.as.down) i)
  have e : Mkd2Op.unmarked.app Δ σ = τ.1 := Subtype.ext hσ
  refine ⟨⟨σ, ?_⟩, Subtype.ext e⟩
  have h2 : Mkd2Op.unmarked.app Δ σ ∈ (underlying (Mkd2Op.{w + 1}).2).obj Δ := e ▸ τ.2
  have h3 : (Mfld2Op.{w + 1} false).2.app Δ σ =
      (Mkd2Op.{w + 1}).2.app Δ (Mkd2Op.unmarked.app Δ σ) :=
    (congrArg (fun g : (Mfld2Op.{w + 1} false).1 ⟶ NFin.{w + 2} => g.app Δ σ)
      unmarked_comp_proj).symm
  change (Mfld2Op.{w + 1} false).2.app Δ σ ∈
    (SSet.Subcomplex.ofSimplex (NFin.pt.{w + 2} 1)).obj Δ
  rw [h3]
  exact h2

/-- A union of discs without marks is one of disks. -/
theorem unmarkedUnderlying_mem_iff {Δ : SimplexCategoryᵒᵖ}
    (x : (underlying (Mfld2Op.{w + 1} false).2 : SSet.{w + 2}).obj Δ) :
    x.1 ∈ (Disk2Op.{w + 1} false false).obj Δ ↔
      (unmarkedUnderlying.app Δ x).1 ∈ Disk2MkdOp.{w + 1}.obj Δ :=
  forall_congr' fun _ => forall_congr' fun _ => (isDiskUnion_unmarked_iff _).symm

variable {V : SSet.{w + 2}} {q : V ⟶ NFin.{w + 2}} {F : (Mkd2Op.{w + 1}).1 ⟶ V}

/-- A left Kan extension from marked discs at a surface without marks restricts to one from
disks. -/
theorem isLeftKanExtendedAt_unmarked {S : Surface.{w + 1} false}
    (h : IsLeftKanExtendedAt q (Mkd2Op.{w + 1}).2 Disk2MkdOp F (Mkd2Op.vertex (unmarked S))) :
    IsLeftKanExtendedAt q (Mfld2Op.{w + 1} false).2 (Disk2Op.{w + 1} false false)
      (Mkd2Op.unmarked ≫ F) (Mfld2Op.vertex S) := by
  rw [← unmarkedUnderlying_vertex] at h
  refine isLeftKanExtendedAt_of_range unmarkedUnderlying
    (fun _ y => (unmarkedUnderlying_mem_iff y).symm) (Mfld2Op.vertex S) ?_ ?_ h
  · rw [unmarkedUnderlying_vertex]
    rintro Δ _ ⟨z, rfl⟩
    exact exists_unmarkedUnderlying_eq _ (range_subcomplexOverCocone_le S Δ ⟨z, rfl⟩)
  · rw [← Category.assoc unmarkedUnderlying, unmarkedUnderlying, underlyingMap_ι, Category.assoc]

/-- The surfaces without marks of a factorization homology of marked surfaces carry a left Kan
extension from disks. -/
theorem isLeftKanExtendedFromDisk2_unmarked
    (h : IsMarkedSurfaceFactorizationHomology.{w + 1, w} q F) :
    IsLeftKanExtendedFromDisk2.{w + 1, w} false false q (Mkd2Op.unmarked ≫ F) :=
  fun S hS => isLeftKanExtendedAt_unmarked (h.2.2.2 (unmarked S) hS)

end FactorizationHomology.Bridge

end
