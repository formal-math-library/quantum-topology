/-
Cofinal cylinders at maps onto one index in categories with selections.
-/
import Canon.Bridge.Proofs.InfinityCat.DiskKanExtension.Cylinder
import Canon.Bridge.Proofs.InfinityCat.SliceProducts
import Canon.Lemmas.InfinityCat.CoherentTransformation
import Canon.Lemmas.InfinityCat.OperadicNerveMemberEdge
import Canon.Lemmas.InfinityCat.OperadicNerveMemberSimplexSum
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.MemberSplit
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Proofs.SplittingLifts

/-!
# Cofinal cylinders from selections

In a category with selections a map `α` onto one index lifts at every family to the union of the
members it keeps.  The parts over the members correspond on slices to the parts of the union
together with those of the discarded members, so when the latter are weakly contractible the lift
has a cofinal cylinder.

See more: Lurie, *Higher algebra*, proof of Theorem 3.1.2.3; Ayala–Francis, *Factorization
homology of topological manifolds*, Proposition 3.9.

## Main results

* `FieldTheoryResults.DefectTriple.exists_isCoCartesianEdge_members`
* `FieldTheoryResults.DefectTriple.exists_lift_hasCofinalCylinder`
-/

open CategoryTheory MonoidalCategory Simplicial SimplicialCategory Opposite SSet InfinityCat
open CartesianMonoidalCategory (fst snd lift)
open InfinityCat.Rectification (idPart)
open InfinityCat.DiskKanExtension Canon.RelativeExtension Limits
open SSet.coneSlice (point)

noncomputable section

namespace FieldTheoryResults.DefectTriple

open OperadicNerve

variable {C : Type 1} [Category.{0} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  (hsel : HasSelections U) (P : C → Prop)
  (hP : ∀ {ι : Type} [Finite ι] {M : ι → C} {S : C} {inc : ∀ i, M i ⟶ S},
    IsDisjointUnion U M S inc → (P S ↔ ∀ i, P (M i)))

/-- The families all whose members have a property. -/
abbrev allMembers : (OperadicNerve U hC) _⦋0⦌ → Prop :=
  fun v => ∀ i, P ((family v).2 i)

include hsel in
/-- The structure map is a coCartesian fibration. -/
theorem isCoCartesianFibration_proj_of_hasSelections :
    IsCoCartesianFibration (proj U hC) := by
  refine ⟨innerFibration_of_quasicategory_nerve (D := FinPtd.{1}) _, fun x f hf => ?_⟩
  have hf' : NFin.δ 1 f = NFin.pt (family x).1 := by
    rw [hf, ← proj_app_vertex (family x), vertex_family]
  obtain ⟨l, α, rfl⟩ := NFin.exists_mk₁_of_δ_one f hf'
  choose Y inc hY using fun j : Fin l =>
    hsel.exists_isDisjointUnion {i : Fin (family x).1 // α i = some j} fun i => (family x).2 i
  refine ⟨edge (Fam.pushHom (family x) α Y inc hY), (δ_one_edge _).trans (vertex_family x), ?_,
    isCoCartesianEdge_edge_pushHom _ α Y inc hY⟩
  refine (proj_app_edge _).trans ?_
  rw [Fam.index_pushHom]

include hsel hP in
/-- CoCartesian lifts keep the families all whose members have the property. -/
theorem exists_isCoCartesianEdge_members (v : (OperadicNerve U hC) _⦋0⦌) (f : NFin.{1} _⦋1⦌)
    (hf : NFin.δ 1 f = (proj U hC).app _ v) (hv : allMembers P v) :
    ∃ e : (OperadicNerve U hC) _⦋1⦌, (OperadicNerve U hC).δ 1 e = v ∧
      (proj U hC).app _ e = f ∧ IsCoCartesianEdge (proj U hC) e ∧
      allMembers P ((OperadicNerve U hC).δ 0 e) := by
  have hf' : NFin.δ 1 f = NFin.pt (family v).1 := by
    rw [hf, ← proj_app_vertex (family v), vertex_family]
  obtain ⟨l, α, rfl⟩ := NFin.exists_mk₁_of_δ_one f hf'
  choose Y inc hY using fun j : Fin l =>
    hsel.exists_isDisjointUnion {i : Fin (family v).1 // α i = some j} fun i => (family v).2 i
  refine ⟨edge (Fam.pushHom (family v) α Y inc hY), (δ_one_edge _).trans (vertex_family v), ?_,
    isCoCartesianEdge_edge_pushHom _ α Y inc hY, ?_⟩
  · refine (proj_app_edge _).trans ?_
    rw [Fam.index_pushHom]
  · rw [δ_zero_edge]
    exact fun j => (hP (hY j)).2 fun i => hv i

/-! ### The transformation to the union of the kept members -/

variable {n : ℕ} (α : Fin n → Option (Fin 1))

/-- The kept indices go to the first target, each discarded one to its own. -/
def targetOf (j : Fin n) : Fin (n + 1) :=
  if (α j).isSome then 0 else j.succ

/-- An index goes to the first target exactly when it is kept. -/
theorem targetOf_eq_zero_iff (j : Fin n) (b : Fin 1) : α j = some b ↔ targetOf α j = 0 := by
  obtain rfl : b = 0 := Subsingleton.elim _ _
  rcases h : α j with _ | c
  · simp [targetOf, h, Fin.succ_ne_zero]
  · simp [targetOf, h, Subsingleton.elim c 0]

variable (U) in
/-- The first target, as a family of one object. -/
def keptTarget : Splitting U (targetOf α) ⥤ (Fin 1 → C) where
  obj s := fun _ => s.tgt 0
  map p := fun _ => p.1.2 0

/-- The first target depends continuously on morphisms. -/
theorem continuous_keptTarget (s t : Splitting U (targetOf α)) (i : Fin 1) :
    Continuous fun g : s ⟶ t => (keptTarget U α).map g i :=
  Splitting.continuous_targets s t 0

variable (hC) in
/-- The simplicial functor of the first target. -/
abbrev keptFunctor : EnrichedFunctor SSet.{0} (Splitting.Model (U := U) hC (targetOf α))
    (Fam U hC) :=
  memberwiseFunctor hsel.injective_map (keptTarget U α) (continuous_keptTarget α)

/-- The kept parts of a splitting make up its first target. -/
theorem isDisjointUnion_kept (s : Splitting U (targetOf α)) (j : Fin 1) :
    IsDisjointUnion U (fun i : {i : Fin n // α i = some j} => s.part i.1) (s.tgt 0)
      fun i => s.inc 0 ⟨i.1, (targetOf_eq_zero_iff α i.1 j).1 i.2⟩ :=
  isDisjointUnion_reindex (Equiv.subtypeEquivRight fun i => targetOf_eq_zero_iff α i j)
    (s.isUnion 0)

/-- The inclusion of the kept parts in the first target. -/
def keptHom (s : Splitting.Model (U := U) hC (targetOf α)) :
    (partsFunctor hC (targetOf α) hsel).obj s ⟶ (keptFunctor hC hsel α).obj s :=
  Fam.pushHom (Fam.ofFn U hC (s : Splitting U (targetOf α)).part) α
    (fun _ => (s : Splitting U (targetOf α)).tgt 0)
    (fun j i => (s : Splitting U (targetOf α)).inc 0 ⟨i.1, (targetOf_eq_zero_iff α i.1 j).1 i.2⟩)
    (isDisjointUnion_kept α s)

/-- The inclusions commute with morphisms of splittings. -/
theorem isNatural_keptHom :
    CoherentNerve.IsNatural (keptHom (hC := hC) hsel α) := by
  intro X Y d x
  refine Fam.simplexMap_injective (ContinuousMap.ext fun t => ?_)
  rw [Fam.simplexMap_sComp, Fam.simplexMap_sComp, Fam.simplexMap_constSimplex,
    Fam.simplexMap_constSimplex]
  let X' : Splitting U (targetOf α) := X
  let Y' : Splitting U (targetOf α) := Y
  let p : X' ⟶ Y' := Objects.simplexMap x t
  refine Subtype.ext (funext fun i => ?_)
  show Fam.compComponent ((keptHom hsel α X).1 i)
      (memberwiseHom (hC := hC) hsel.injective_map ((keptTarget U α).map p)).1 =
    Fam.compComponent ((memberwiseHom (hC := hC) hsel.injective_map
      ((Splitting.parts U (targetOf α)).map p)).1 i) (keptHom hsel α Y).1
  rcases hi : α i with _ | b
  · refine Eq.trans (congrArg (fun c => Fam.compComponent c _)
      (Fam.pushHom_apply_of_eq_none (Fam.ofFn U hC X'.part) α _ _ _ hi)) ?_
    exact (Fam.compComponent_inr_of_eq_inl _
      (Fam.pushHom_apply_of_eq_none (Fam.ofFn U hC Y'.part) α _ _ _ hi)).symm
  · refine Eq.trans (congrArg (fun c => Fam.compComponent c _)
      (Fam.pushHom_apply_of_eq_some (Fam.ofFn U hC X'.part) α _ _ _ hi)) ?_
    refine (Fam.compComponent_inr_of_eq_inr _ rfl).trans (Eq.trans ?_
      (Fam.compComponent_inr_of_eq_inr _
        (Fam.pushHom_apply_of_eq_some (Fam.ofFn U hC Y'.part) α _ _ _ hi)).symm)
    exact congrArg (fun e : X'.part i ⟶ Y'.tgt 0 =>
      (Sum.inr ⟨b, e⟩ : Fam.Component (Fam.ofFn U hC X'.part)
        (Fam.ofFn U hC fun _ : Fin 1 => Y'.tgt 0) i))
      (p.2 0 ⟨i, (targetOf_eq_zero_iff α i b).1 hi⟩)

/-- The members of a functor given member by member. -/
theorem memberwiseHom_member {k : ℕ} {X Y : Fin k → C} (f : ∀ i, X i ⟶ Y i) (i : Fin k) :
    Fam.memberIncl (Fam.ofFn U hC X) i ≫ memberwiseHom hsel.injective_map f ≫
        Fam.memberHom (Fam.ofFn U hC Y) i =
      memberwiseHom hsel.injective_map fun _ : Fin 1 => f i := by
  refine Subtype.ext (funext fun q => ?_)
  obtain rfl : q = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  rw [Fam.comp_apply, Fam.memberIncl_apply]
  refine (Fam.compComponent_inr_id (X := Fam.ofFn U hC X) _ i).trans ?_
  rw [Fam.comp_apply]
  refine (Fam.compComponent_inr_of_eq_inr (X := Fam.ofFn U hC X) (Y := Fam.ofFn U hC Y) (i := i)
    (j := i) (f i) (Fam.memberHom_apply_self (Fam.ofFn U hC Y) i)).trans ?_
  rw [Category.comp_id]
  rfl

include hsel in
/-- The first member of the targets is the first target. -/
theorem memberSimplex_targets {d : SimplexCategoryᵒᵖ}
    (σ : (SimplicialNerve (Splitting.Model (U := U) hC (targetOf α))).obj d)
    (h : IsOver (n + 1) ((CoherentNerve.mapOfEnriched
      (targetsFunctor hC (targetOf α) hsel)).app d σ)) :
    memberSimplex h 0 = (CoherentNerve.mapOfEnriched (keptFunctor hC hsel α)).app d σ := by
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun a b => (Category.comp_id _).trans ?_
  ext e v
  refine Fam.simplexMap_injective (ContinuousMap.ext fun t => ?_)
  let F := targetsFunctor hC (targetOf α) hsel
  let x := (σ.map a b).app e v
  show Fam.simplexMap (CoherentNerve.sComp
      (CoherentNerve.constSimplex (Fam.memberIncl (F.obj (σ.obj a)) (0 : Fin (n + 1))) e)
      (CoherentNerve.sComp ((F.map (σ.obj a) (σ.obj b)).app e x)
        (CoherentNerve.constSimplex (Fam.memberHom (F.obj (σ.obj b)) (0 : Fin (n + 1))) e))) t =
    Fam.simplexMap (((keptFunctor hC hsel α).map (σ.obj a) (σ.obj b)).app e x) t
  rw [Fam.simplexMap_sComp, Fam.simplexMap_sComp, Fam.simplexMap_constSimplex,
    Fam.simplexMap_constSimplex]
  exact memberwiseHom_member hsel
    ((Splitting.targets U (targetOf α)).map (Objects.simplexMap x t)) 0

/-! ### The cylinder -/

include hsel hP in
/-- Parts and targets have the property together. -/
theorem allMembers_parts_iff {τ : Fin n → Fin (n + 1)}
    (v : (SimplicialNerve (Splitting.Model (U := U) hC τ)) _⦋0⦌) :
    allMembers P ((CoherentNerve.mapOfEnriched (partsFunctor hC τ hsel)).app _ v) ↔
      allMembers P ((CoherentNerve.mapOfEnriched (targetsFunctor hC τ hsel)).app _ v) := by
  let s : Splitting U τ := (point v : Splitting.Model (U := U) hC τ)
  show (∀ j, P (s.part j)) ↔ ∀ b, P (s.tgt b)
  exact ⟨fun h b => (hP (s.isUnion b)).2 fun j => h j.1,
    fun h j => (hP (s.isUnion (τ j))).1 (h (τ j)) ⟨j, rfl⟩⟩

/-! ### The projection to a member -/

/-- The families over a length all whose members have the property. -/
abbrev membersPart (N : ℕ) : (fibre (proj U hC) (NFin.pt.{1} N) : SSet.{1}).Subcomplex :=
  ((OperadicNerve U hC).fullSubcomplex_o (allMembers P)).preimage
    (fibre (proj U hC) (NFin.pt.{1} N)).ι

/-- A simplex of families has members with the property when its members do. -/
theorem mem_membersPart_iff {N : ℕ} {m : SimplexCategoryᵒᵖ}
    (σ : (fibre (proj U hC) (NFin.pt.{1} N) : SSet.{1}).obj m) :
    σ ∈ (membersPart P N).obj m ↔
      ∀ i, (memberMap U hC N i).app m σ ∈ (membersPart P 1).obj m := by
  refine ⟨fun hσ i v => ?_, fun hσ v => ?_⟩
  · have e := NatTrans.naturality_apply (memberMap U hC N i)
      (SimplexCategory.const ⦋0⦌ m.unop v).op σ
    have h := forall_memberMap P i
      ((fibre (proj U hC) (NFin.pt.{1} N) : SSet.{1}).map
        (SimplexCategory.const ⦋0⦌ m.unop v).op σ) (hσ v)
    exact (congrArg (fun z => allMembers P (Subtype.val z)) e).mp h
  · refine forall_member_of_memberMap P
      (v := (fibre (proj U hC) (NFin.pt.{1} N) : SSet.{1}).map
        (SimplexCategory.const ⦋0⦌ m.unop v).op σ) fun i => ?_
    have e := NatTrans.naturality_apply (memberMap U hC N i)
      (SimplexCategory.const ⦋0⦌ m.unop v).op σ
    exact (congrArg (fun z => allMembers P (Subtype.val z)) e).mpr (hσ i v)

/-- The projection of a part of a slice to that over a member. -/
abbrev memberProj (N : ℕ) (i : Fin N)
    (y : (fibre (proj U hC) (NFin.pt.{1} N) : SSet.{1}) _⦋0⦌) :
    ((membersPart P N).preimage (SSet.overVertex.forget y) : SSet.{1}) ⟶
      ((membersPart P 1).preimage
        (SSet.overVertex.forget ((memberMap U hC N i).app _ y)) : SSet.{1}) :=
  sliceProj (fun i => memberMap U hC N i) y (membersPart P N) (fun _ => membersPart P 1)
    (mem_membersPart_iff P) i

/-- With weakly contractible parts of slices over single objects, projecting to a member is
cofinal. -/
theorem isCofinal_memberProj
    (hcontr : ∀ y : (OperadicNerve U hC) _⦋0⦌, (proj U hC).app _ y = NFin.pt.{1} 1 →
      SSet.IsCofinal (SSet.toPt_o (idPart (proj U hC) (allMembers P) y : SSet.{1})))
    (N : ℕ) (i : Fin N) (y : (fibre (proj U hC) (NFin.pt.{1} N) : SSet.{1}) _⦋0⦌) :
    SSet.IsCofinal (memberProj P N i y) := by
  let M' : ∀ _ : Fin N, (fibre (proj U hC) (NFin.pt.{1} N) : SSet.{1}) ⟶
      (fibre (proj U hC) (NFin.pt.{1} 1) : SSet.{1}) := memberMap U hC N
  have : IsIso (Pi.lift M') :=
    isIso_pi_lift_of_bijective _ _ (fun _ _ _ h => eq_of_memberMap_eq h)
      fun _ w => exists_memberMap_eq w
  let q := sliceProj M' y (membersPart P N) (fun _ => membersPart P 1) (mem_membersPart_iff P)
  have := isIso_pi_lift_sliceProj M' y (membersPart P N) (fun _ => membersPart P 1)
    (mem_membersPart_iff P)
  show SSet.IsCofinal (q i)
  rw [← Pi.lift_π q i]
  refine (SSet.isCofinal_of_rightAnodyne (SSet.rightAnodyne.of_isIso _)).comp
    (SSet.IsCofinal.piProjection _ i fun j _ => ?_)
  let z := (M' j).app _ y
  have hz : (proj U hC).app _ z.1 = NFin.pt.{1} 1 := (vertex_mem_fibre_iff _ _ _).1 z.2
  have := isIso_fibreSlicePartMap (proj U hC) (allMembers P) z hz
  have e := (SSet.isCofinal_of_rightAnodyne (SSet.rightAnodyne.of_isIso
    (fibreSlicePartMap (proj U hC) (allMembers P) z hz))).comp (hcontr z.1 hz)
  exact (stdSimplex.isTerminalObj₀.hom_ext (SSet.toPt_o _)
    (fibreSlicePartMap (proj U hC) (allMembers P) z hz ≫ SSet.toPt_o _)) ▸ e

include hsel hP in
/-- **Maps onto one index lift with cofinal cylinders.** -/
theorem exists_lift_hasCofinalCylinder
    (hcontr : ∀ y : (OperadicNerve U hC) _⦋0⦌, (proj U hC).app _ y = NFin.pt.{1} 1 →
      SSet.IsCofinal (SSet.toPt_o (idPart (proj U hC) (allMembers P) y : SSet.{1})))
    (x : (OperadicNerve U hC) _⦋0⦌) (f : NFin.{1} _⦋1⦌)
    (hf : NFin.δ 1 f = (proj U hC).app _ x) (hf₀ : NFin.δ 0 f = NFin.pt 1) :
    ∃ e : (OperadicNerve U hC) _⦋1⦌, (OperadicNerve U hC).δ 1 e = x ∧
      (proj U hC).app _ e = f ∧ IsCoCartesianEdge (proj U hC) e ∧
      HasCofinalCylinder (proj U hC) (allMembers P) e := by
  let π := proj U hC
  obtain ⟨⟨k, M⟩, rfl⟩ : ∃ X : Fam U hC, x = vertex X := ⟨family x, (vertex_family x).symm⟩
  obtain ⟨l, α, rfl⟩ := NFin.exists_mk₁_of_δ_one f (hf.trans (proj_app_vertex _))
  obtain rfl : l = 1 := congrArg (fun o : NFin.{1} _⦋0⦌ => (o.obj 0).down) hf₀
  change Fin k → Option (Fin 1) at α
  let τ := targetOf α
  choose T inc hT using fun b : Fin (k + 1) =>
    hsel.exists_isDisjointUnion {j : Fin k // τ j = b} fun j => M j.1
  let D := Splitting.Model (U := U) hC τ
  let s₀ : D := (⟨M, T, inc, hT⟩ : Splitting U τ)
  let a : (SimplicialNerve D) _⦋0⦌ :=
    (CoherentNerve.ofNerve D).app _ (nerveEquiv.symm s₀)
  let G₀ := partsFunctor hC τ hsel
  let G₁ := targetsFunctor hC τ hsel
  let G := keptFunctor hC hsel α
  let h : SimplicialNerve D ⊗ Δ[1] ⟶ OperadicNerve U hC :=
    CoherentNerve.transformation (keptHom hsel α) (isNatural_keptHom hsel α)
  have hval₀ : ∀ {d : SimplexCategory} (z : (SimplicialNerve D).obj (op d)),
      DiskKanExtension.value h z (SimplexCategory.const d ⦋1⦌ 0) =
        (CoherentNerve.mapOfEnriched G₀).app _ z := fun z =>
    ConcreteCategory.congr_hom (congr_app (CoherentNerve.ι₀_comp_transformation
      (keptHom hsel α) (isNatural_keptHom hsel α)) _) z
  have hval₁ : ∀ {d : SimplexCategory} (z : (SimplicialNerve D).obj (op d)),
      DiskKanExtension.value h z (SimplexCategory.const d ⦋1⦌ 1) =
        (CoherentNerve.mapOfEnriched G).app _ z := fun z =>
    ConcreteCategory.congr_hom (congr_app (CoherentNerve.ι₁_comp_transformation
      (keptHom hsel α) (isNatural_keptHom hsel α)) _) z
  have hcomp : ∀ v : (SimplicialNerve D) _⦋0⦌,
      componentEdge h v = edge (keptHom hsel α (point v)) := fun v => by
    refine (component_eq_app_σ h v).trans ?_
    refine Eq.trans (congrArg (fun t => h.app (op ⦋1⦌) ((SimplicialNerve D).σ 0 v, t)) ?_)
      (CoherentNerve.transformation_app_edge (keptHom hsel α) (isNatural_keptHom hsel α) v)
    exact stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun i => by fin_cases i <;> rfl)))
  have hcc : ∀ v, IsCoCartesianEdge π (componentEdge h v) := fun v => by
    let s : Splitting U τ := (point v : D)
    exact (congrArg (IsCoCartesianEdge π) (hcomp v)).mpr
      (isCoCartesianEdge_edge_pushHom (Fam.ofFn U hC s.part) α (fun _ => s.tgt 0)
        (fun j i => s.inc 0 ⟨i.1, (targetOf_eq_zero_iff α i.1 j).1 i.2⟩)
        (isDisjointUnion_kept α s))
  have ha : (CoherentNerve.mapOfEnriched G₀).app _ a = vertex (⟨k, M⟩ : Fam U hC) :=
    CoherentNerve.vertex_ext rfl
  refine ⟨componentEdge h a, ?_, ?_, hcc a, ?_⟩
  · refine Eq.trans (congrArg (fun q => (OperadicNerve U hC).map (Quiver.Hom.op q) _)
      SimplexCategory.δ_one_eq_const) ?_
    exact (map_componentEdge h a 0).trans ((hval₀ a).trans ha)
  · rw [hcomp]
    refine (proj_app_edge _).trans ?_
    exact congrArg ComposableArrows.mk₁ (Fam.index_pushHom (Fam.ofFn U hC M) α (fun _ => T 0)
      (fun j i => inc 0 ⟨i.1, (targetOf_eq_zero_iff α i.1 j).1 i.2⟩) (isDisjointUnion_kept α s₀))
  -- the parts of slices
  let P' : (OperadicNerve U hC) _⦋0⦌ → Prop := allMembers P
  let F₀ := toFibre G₀ (range_memberwiseFunctor_le _ _ _)
  let F₁ := toFibre G₁ (range_memberwiseFunctor_le _ _ _)
  let r₀ := sliceLift G₀ (range_memberwiseFunctor_le _ _ _) P' a
  let r₁ := sliceLift G₁ (range_memberwiseFunctor_le _ _ _) P' a
  have hK : partOver G₀ P' a = partOver G₁ P' a :=
    congrArg (fun p => ((SimplicialNerve D).fullSubcomplex_o p).preimage (SSet.overVertex.forget a))
      (funext fun v => propext (allMembers_parts_iff hsel P hP v))
  have hπ : IsCoCartesianFibration π := isCoCartesianFibration_proj_of_hasSelections hsel
  have hlift := exists_isCoCartesianEdge_members (hC := hC) hsel P hP
  have hq := isCofinal_memberProj P hcontr (k + 1) 0 (F₁.app _ a)
  have htf : ∀ {A B : SSet.{1}} (φ : A ⟶ B), trivialFibrations φ → SSet.IsCofinal φ :=
    fun φ hφ => SSet.isCofinal_of_trivialFibrations_comp (g := 𝟙 _) (by rwa [Category.comp_id])
      fun _ _ j _ => inferInstance
  have hle : ∀ (A B : (SSet.overVertex a).Subcomplex) (h : A = B),
      SSet.IsCofinal (Subcomplex.homOfLE h.le) := by
    rintro A _ rfl
    rw [Subcomplex.homOfLE_refl]
    exact SSet.isCofinal_of_rightAnodyne (SSet.rightAnodyne.of_isIso _)
  refine hasCofinalCylinder_of_homotopy h hcc a (x := (F₀.app _ a).1)
    (y := ((memberMap U hC (k + 1) 0).app _ (F₁.app _ a)).1) (hval₀ a) ?_ (partOver G₁ P' a).ι
    (Subcomplex.homOfLE hK.ge ≫ r₀ ≫ fibreSliceIncl π P' (F₀.app _ a))
    (r₁ ≫ memberProj P (k + 1) 0 (F₁.app _ a) ≫
      fibreSliceIncl π P' ((memberMap U hC (k + 1) 0).app _ (F₁.app _ a)))
    (fun m σ => (hval₀ σ.1.1).symm) (fun m σ => ?_) ?_ ?_
  · exact (hval₁ a).trans (memberSimplex_targets hsel α a _).symm
  · exact (memberSimplex_targets hsel α σ.1.1 _).trans (hval₁ σ.1.1).symm
  · exact (hle _ _ hK.symm).comp ((htf _ (trivialFibrations_sliceLift_parts hsel P' a)).comp
      (isCofinal_fibreSliceIncl hπ hlift _))
  · exact (htf _ (trivialFibrations_sliceLift_targets hsel P' a)).comp
      (hq.comp (isCofinal_fibreSliceIncl hπ hlift _))

end FieldTheoryResults.DefectTriple

end
