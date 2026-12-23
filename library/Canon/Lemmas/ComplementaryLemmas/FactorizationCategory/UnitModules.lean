import Canon.AlgebraicGeometry.RanSpace.FactorizationCategory.MarkedFamily
import Canon.InfinityCat.AlgebraObjects
import Canon.Lemmas.ComplementaryLemmas.FactorizationCategory.Unit
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.Monadicity.MonadOfAdjunction
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan
import Canon.Lemmas.SatakeTheory.Unique.Cobar.MapsExtending

/-!
# Modules over the unit of a lax factorization category

A factorization module at a finite set `z` over the unit of a lax factorization category has
coCartesian edges only, so it is determined by its value at `z`, which is an arbitrary object.

## Main definitions

* `ComplementaryLemmas.sectionModules s z`: the modules at `z` over a section `s`.

## Main results

* `ComplementaryLemmas.isCoCartesianEdge_of_unmarked`: the edges of a module over the unit.
* `ComplementaryLemmas.isEquivalence_sectionModules`: the modules over the unit are the objects.
-/

universe w u

open CategoryTheory SSet Simplicial Opposite InfinityCat MonoidalCategory CartesianMonoidalCategory
open SatakeTheory

namespace ComplementaryLemmas

variable {P : Type u} {V : PresentableBase.{w, u}} {C : LaxFactorizationCategory P V} {z : Finset P}

/-! ### The edges of a module over the unit -/

section Edges

variable {M : nerve (MarkedFamily z) ⟶ C.total}

/-- **Modules over the unit algebra have coCartesian edges only.** -/
theorem isCoCartesianEdge_of_unmarked (hM : M ≫ C.proj = MarkedFamily.toFamilies z)
    (hs : ∀ e, IsCoCartesianEdge C.proj ((MarkedFamily.ofFamilies z ≫ M).app _ e))
    (hu : ∀ e, PointFamily.IsUnionEdge ((MarkedFamily.toFamilies z).app _ e) →
      IsCoCartesianEdge C.proj (M.app _ e)) (e : (nerve (MarkedFamily z)) _⦋1⦌) :
    IsCoCartesianEdge C.proj (M.app _ e) := by
  classical
  have hC := C.isCoCartesianFibration_proj
  have hone {i j : Fin 1} : some i = some j := congrArg some (Subsingleton.elim i j)
  let z₀ : MarkedFamily z := MarkedFamily.single (Finset.Subset.refl z)
  let W {X Y : MarkedFamily z} (f : X ⟶ Y) : Prop :=
    IsCoCartesianEdge C.proj ((nerve.edgeMk f).map M).edge
  have tri {X Y T : MarkedFamily z} (f : X ⟶ Y) (g : Y ⟶ T) : Nonempty (Edge.CompStruct
      ((nerve.edgeMk f).map M) ((nerve.edgeMk g).map M) ((nerve.edgeMk (f ≫ g)).map M)) :=
    ((nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl).map fun c => c.map M
  have hcomp {X Y T : MarkedFamily z} {f : X ⟶ Y} {g : Y ⟶ T} (hf : W f) (hg : W g) :
      W (f ≫ g) := by
    obtain ⟨c⟩ := tri f g
    have := IsCoCartesianEdge.long_of_triangle hC.1 c.simplex (c.d₂.symm ▸ hf) (c.d₀.symm ▸ hg)
    rwa [c.d₁] at this
  have hunion {X Y : MarkedFamily z} (f : X ⟶ Y) (hf : PointFamily.Hom.IsUnion f.right) : W f :=
    hu _ hf
  let member (Y : MarkedFamily z) (i : Fin Y.right.card) :
      Y ⟶ Under.mk (Y.hom ≫ Y.right.member i) := Under.homMk (Y.right.member i) rfl
  have hmem {X Y : MarkedFamily z} (f : X ⟶ Y) (h : ∀ i, W (f ≫ member Y i)) : W f := by
    refine LaxFactorizationCategory.isCoCartesianEdge_of_members ((nerve.edgeMk f).map M)
      (S := Y.right) ?_ fun i => ⟨_, (nerve.edgeMk (member Y i)).map M, _,
        hunion _ (Y.right.isUnion_member i), ?_, tri _ _, h i⟩
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app hM (op ⦋0⦌)) (nerveEquiv.symm Y)
    · refine (ConcreteCategory.congr_hom (NatTrans.congr_app hM _) _).trans ?_
      exact ComposableArrows.ext₁ rfl rfl
        ((Category.comp_id _).symm.trans (Category.id_comp _).symm)
  have hcast {Y Y' : MarkedFamily z} (e : Y = Y') (h : ∀ f : z₀ ⟶ Y', W f) (f : z₀ ⟶ Y) : W f := by
    subst e
    exact h f
  -- the morphisms from `z`, marked, to a family without a marked member
  have hnone (S : PointFamily P) (f : z₀ ⟶ (MarkedFamily.unmarked z).obj S) : W f := by
    let o : PointFamily.nil P ⟶ S := PointFamily.isInitialNil.to S
    let g : z₀ ⟶ (MarkedFamily.unmarked z).obj (PointFamily.nil P) :=
      Under.homMk ⟨fun _ => none, nofun, nofun⟩ (PointFamily.Hom.ext rfl)
    obtain rfl : g ≫ (MarkedFamily.unmarked z).map o = f := Under.mkIdInitial.hom_ext _ _
    refine hcomp (hunion _ fun j => Fin.elim0 j) ?_
    have e : (MarkedFamily.ofFamilies z).app _ (nerve.edgeMk o).edge =
        (nerve.edgeMk ((MarkedFamily.unmarked z).map o)).edge :=
      ComposableArrows.ext₁ rfl rfl ((Category.comp_id _).symm.trans (Category.id_comp _).symm)
    exact (congrArg (fun e => IsCoCartesianEdge C.proj (M.app _ e)) e).mp (hs _)
  -- a morphism from `z` is tested on the marked member of its target
  have hset {Y : MarkedFamily z} (h : ∀ i, Y.hom.map (0 : Fin 1) = some i →
      ∀ f : z₀ ⟶ Under.mk (Y.hom ≫ Y.right.member i), W f) (f : z₀ ⟶ Y) : W f := by
    refine hmem f fun i => ?_
    by_cases hi : Y.hom.map (0 : Fin 1) = some i
    · exact h i hi _
    · refine hcast (congrArg Under.mk (PointFamily.Hom.ext (funext fun j => ?_)))
        (hnone (PointFamily.single (Y.right.set i))) _
      obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact Option.bind_eq_none_iff.2 fun l hl => if_neg fun h : l = i => hi (h ▸ hl)
  -- the morphisms from `z` to a set `T` that contains it, through the pair of `z` and the rest
  have hsome {T : Finset P} (h : z ⊆ T) (f : z₀ ⟶ MarkedFamily.single h) : W f := by
    let Q : MarkedFamily z := Under.mk (Y := PointFamily.pair z (T \ z))
      { map _ := some (0 : Fin 2)
        subset hi := Option.some.inj hi ▸ Finset.Subset.refl z
        disjoint {i i' _} _ _ hne := absurd (Subsingleton.elim (α := Fin 1) i i') hne }
    let g : Q ⟶ MarkedFamily.single h := Under.homMk
      { map _ := some (0 : Fin 1)
        subset {i _} _ := (Fin.forall_fin_two.2 ⟨h, Finset.sdiff_subset⟩ :
          ∀ i : Fin 2, ![z, T \ z] i ⊆ T) i
        disjoint {i i' _} _ _ := (Fin.forall_fin_two.2
          ⟨Fin.forall_fin_two.2 ⟨fun hne => absurd rfl hne, fun _ => Finset.disjoint_sdiff⟩,
            Fin.forall_fin_two.2 ⟨fun _ => Finset.sdiff_disjoint, fun hne => absurd rfl hne⟩⟩ :
          ∀ i i' : Fin 2, i ≠ i' → Disjoint (![z, T \ z] i) (![z, T \ z] i')) i i' }
      (PointFamily.Hom.ext (funext fun _ => hone))
    obtain rfl : Under.mkIdInitial.to Q ≫ g = f := Under.mkIdInitial.hom_ext _ _
    refine hcomp (hset (fun i hi g => ?_) _) (hunion _ fun j p hp => ?_)
    · obtain rfl : (0 : Fin 2) = i := Option.some.inj hi
      exact hunion g fun j p hp => ⟨(0 : Fin 1), (congrArg (fun f : PointFamily.single z ⟶ _ =>
        f.map (0 : Fin 1)) (Under.w g)).trans hone, hp⟩
    · by_cases hz : p ∈ z
      · exact ⟨(0 : Fin 2), hone, hz⟩
      · exact ⟨(1 : Fin 2), hone, Finset.mem_sdiff.2 ⟨hp, hz⟩⟩
  have hall (Y : MarkedFamily z) (f : z₀ ⟶ Y) : W f := by
    refine hset (fun i hi => hcast (congrArg Under.mk (PointFamily.Hom.ext (funext fun j => ?_)))
      (hsome (Y.hom.subset hi))) f
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact Option.bind_eq_some_iff.2 ⟨i, hi, if_pos rfl⟩
  obtain ⟨c⟩ := tri (Under.mkIdInitial.to _) (ComposableArrows.hom e)
  have := IsCoCartesianEdge.second_of_triangle hC.1 c.simplex (c.d₂.symm ▸ hall _ _)
    (c.d₁.symm ▸ hall _ _)
  rw [c.d₀] at this
  have he : (nerve.edgeMk (ComposableArrows.hom e)).edge = e :=
    ComposableArrows.ext₁ rfl rfl ((Category.comp_id _).symm.trans (Category.id_comp _).symm)
  exact (congrArg (fun e => IsCoCartesianEdge C.proj (M.app _ e)) he).mp this

end Edges

/-! ### The infinity-category of modules -/

variable (s : nerve (PointFamily P) ⟶ C.total)

/-- The modules at `z` over a section `s` that carries unions of disjoint sets to products. -/
noncomputable def sectionModules (z : Finset P) :
    ((ihom (nerve (MarkedFamily z))).obj C.total).Subcomplex :=
  mapsExtending (MarkedFamily.ofFamilies z) (MarkedFamily.toFamilies z) C.proj s ⊓
    InfinityCat.fullSubcomplex _ {x | ∃ F : nerve (MarkedFamily z) ⟶ C.total,
      homVertexEquiv _ _ F = x ∧ F ≫ C.proj = MarkedFamily.toFamilies z ∧
        MarkedFamily.ofFamilies z ≫ F = s ∧
          ∀ e, PointFamily.IsUnionEdge ((MarkedFamily.toFamilies z).app _ e) →
            IsCoCartesianEdge C.proj (F.app _ e)}

/-- The value of a module at `z` is an object of `C_z`. -/
theorem sectionModules_le (z : Finset P) :
    Subcomplex.range ((sectionModules s z).ι ≫
      evalVertex C.total (nerveEquiv.symm (MarkedFamily.single (Finset.Subset.refl z)))) ≤
        fibre C.proj (PointFamily.single z).pt :=
  (range_evalVertex_le C.proj (MarkedFamily.toFamilies z) _
    (inf_le_left.trans inf_le_left)).trans_eq (congrArg (fibre C.proj) (ComposableArrows.ext₀ rfl))

variable {s} {L : SSet.{u}}

/-- The modules over the unit are the maps with coCartesian edges that lie over the families and
have the value `s` without a marked member. -/
theorem range_curry_le_sectionModules_iff (hs : ∀ e, IsCoCartesianEdge C.proj (s.app _ e))
    {u : nerve (MarkedFamily z) ⊗ L ⟶ C.total} :
    Subcomplex.range (MonoidalClosed.curry u) ≤ sectionModules s z ↔
      u ≫ C.proj = fst _ _ ≫ MarkedFamily.toFamilies z ∧
        MarkedFamily.ofFamilies z ▷ L ≫ u = fst _ _ ≫ s ∧
          ∀ (e : (nerve (MarkedFamily z)) _⦋1⦌) (y : L _⦋0⦌),
            IsCoCartesianEdge C.proj (u.app _ (e, L.σ 0 y)) := by
  have hval (e : (nerve (MarkedFamily z)) _⦋1⦌) (y : L _⦋0⦌) :
      IsCoCartesianEdge C.proj
          (((homVertexEquiv _ _).symm ((MonoidalClosed.curry u).app _ y)).app _ e) ↔
        IsCoCartesianEdge C.proj (u.app _ (e, L.σ 0 y)) := by
    rw [Monadicity.homVertexEquiv_symm_curry_app]
    exact iff_of_eq
      (congrArg (fun t => IsCoCartesianEdge C.proj (u.app _ (e, t))) (const_app_one y e))
  constructor
  · intro h
    let k : L ⟶ MapsExtending (MarkedFamily.ofFamilies z) (MarkedFamily.toFamilies z) C.proj s :=
      Subcomplex.lift (MonoidalClosed.curry u) (h.trans inf_le_left)
    have hk : u = nerve (MarkedFamily z) ◁ k ≫ MapsExtending.family _ _ _ _ := by
      rw [MapsExtending.family, ← MonoidalClosed.uncurry_natural_left, Subcomplex.lift_ι,
        MonoidalClosed.uncurry_curry]
    refine ⟨?_, ?_, fun e y => (hval e y).1 ?_⟩
    · rw [hk, Category.assoc, MapsExtending.family_comp, whiskerLeft_fst_assoc]
    · rw [hk, ← whisker_exchange_assoc, MapsExtending.family_base, whiskerLeft_fst_assoc]
    · obtain ⟨F, hF, hFq, hFs, hFu⟩ := (vertex_mem_fullSubcomplex_iff _).1 (h _ ⟨y, rfl⟩).2
      rw [← hF, Equiv.symm_apply_apply]
      exact isCoCartesianEdge_of_unmarked hFq (by rwa [hFs]) hFu e
  · rintro ⟨hu, hus, hue⟩
    have h := MapsExtending.range_curry_le u hu hus
    refine le_inf h (range_le_fullSubcomplex _ fun y =>
      ⟨_, Equiv.apply_symm_apply _ _, ?_, ?_, fun e _ => (hval e y).2 (hue e y)⟩)
    · rw [Monadicity.homVertexEquiv_symm_curry_app, Category.assoc, hu, lift_fst_assoc,
        Category.id_comp]
    · rw [Monadicity.homVertexEquiv_symm_curry_app, ← Category.assoc,
        show MarkedFamily.ofFamilies z ≫ lift (𝟙 _) (SSet.const y) =
          lift (𝟙 _) (SSet.const y) ≫ MarkedFamily.ofFamilies z ▷ L from rfl, Category.assoc, hus,
        lift_fst_assoc, Category.id_comp]

/-! ### Evaluation -/

/-- The set `z`, marked, is not among the families without a marked member. -/
theorem disjoint_marked (z : Finset P) : Disjoint
    (Subcomplex.range (SSet.const (nerveEquiv.symm (MarkedFamily.single (Finset.Subset.refl z))) :
      Δ[0] ⟶ nerve (MarkedFamily z))) (Subcomplex.range (MarkedFamily.ofFamilies z)) := by
  refine disjoint_iff_inf_le.2 fun Δ y hy => ?_
  obtain ⟨⟨p, hp⟩, ⟨a, ha⟩⟩ := hy
  have h : true = false := congrArg (fun y : ComposableArrows (MarkedFamily z) Δ.unop.len =>
    ((y.obj 0).hom.map (0 : Fin 1)).isSome) (hp.trans ha.symm)
  exact Bool.noConfusion h

/-- The sections with coCartesian edges over the families with a marked member extend from the set
`z`, marked, and the families without a marked member. -/
theorem extends_marked (z : Finset P) : MarkedPair.Extends C.proj (MarkedFamily.toFamilies z)
    (Subcomplex.range (SSet.const (nerveEquiv.symm (MarkedFamily.single (Finset.Subset.refl z))) :
      Δ[0] ⟶ nerve (MarkedFamily z)) ⊔ Subcomplex.range (MarkedFamily.ofFamilies z)) ⊤ := by
  have := mono_of_mono_fac (MarkedFamily.ofFamilies_toFamilies z)
  exact extends_vertex_sup_range C.isCoCartesianFibration_proj (disjoint_marked z)
    (extends_bot_range _ C.extends_bot)
    (extends_initialObject C.isCoCartesianFibration_proj Under.mkIdInitial _)

/-- Evaluation at `z` of the modules over the unit is a trivial fibration. -/
theorem trivialFibrations_sectionModules (hs : s ≫ C.proj = 𝟙 _)
    (hs' : ∀ e, IsCoCartesianEdge C.proj (s.app _ e)) (z : Finset P) :
    trivialFibrations (Subcomplex.lift _ (sectionModules_le s z)) := by
  refine (congrArg (fun W => W (Subcomplex.lift _ (sectionModules_le s z)))
    rlp_monomorphisms).mpr ?_
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {k b} sq => ?_⟩
  have hev {O X L : SSet.{u}} (g : L ⟶ (ihom O).obj X) (a : O _⦋0⦌) :
      g ≫ evalVertex X a = lift (SSet.const a) (𝟙 L) ≫ MonoidalClosed.uncurry g := by
    rw [evalVertex, comp_lift_assoc, comp_const, Category.comp_id, MonoidalClosed.uncurry_eq,
      lift_whiskerLeft_assoc, Category.id_comp]
  obtain ⟨hk, hks, hke⟩ := (range_curry_le_sectionModules_iff hs'
    (u := MonoidalClosed.uncurry (k ≫ (sectionModules s z).ι))).1 (by
      rw [MonoidalClosed.curry_uncurry]
      rintro Δ _ ⟨y, rfl⟩
      exact (k.app Δ y).2)
  obtain ⟨w, hw, hwe, hws, hwx, hwk⟩ := exists_family_of_extends C.isCoCartesianFibration_proj.1
    (extends_marked z) (disjoint_marked z) (MarkedFamily.ofFamilies_toFamilies z) hs hs' _ _ hk hke
    hks (b ≫ (fibre _ _).ι)
    (by
      rw [Category.assoc, fibre_ι_comp, comp_const]
      exact congrArg SSet.const (ComposableArrows.ext₀ rfl))
    ((hev (k ≫ (sectionModules s z).ι) _).symm.trans ((Category.assoc _ _ _).trans
      ((congrArg (· ≫ (fibre _ _).ι) sq.w).trans (Category.assoc _ _ _))))
  refine ⟨⟨⟨Subcomplex.lift (MonoidalClosed.curry w)
    ((range_curry_le_sectionModules_iff hs').2 ⟨hw, hws, hwe⟩),
    (cancel_mono (sectionModules s z).ι).1 ?_, (cancel_mono (fibre _ _).ι).1 ?_⟩⟩⟩
  · rw [Category.assoc, Subcomplex.lift_ι, ← MonoidalClosed.curry_natural_left, hwk,
      MonoidalClosed.curry_uncurry]
  · refine Eq.trans ?_ hwx
    exact (hev (MonoidalClosed.curry w) _).trans (by rw [MonoidalClosed.uncurry_curry])

/-- **The modules over the unit algebra at `z` are the objects of `C_z`.** -/
theorem isEquivalence_sectionModules (hs : s ≫ C.proj = 𝟙 _)
    (hs' : ∀ e, IsCoCartesianEdge C.proj (s.app _ e)) (z : Finset P) :
    IsEquivalence (Subcomplex.lift _ (sectionModules_le s z)) := by
  have h := trivialFibrations_sectionModules hs hs' z
  have := quasicategory_of_trivialFibrations h
  exact isEquivalence_of_trivialFibration _ fun n =>
    h _ (MorphismProperty.monomorphisms.infer_property _)

end ComplementaryLemmas
