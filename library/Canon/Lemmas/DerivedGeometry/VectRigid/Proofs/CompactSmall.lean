import Canon.Lemmas.DerivedGeometry.DGModule.ShiftClasses
import Canon.Lemmas.DerivedGeometry.DGModule.SmallRetract
import Canon.Lemmas.InfinityCat.Proofs.FiniteStages

/-!
# Compact modules are small

A map from a module to a semifree module whose generators fall into parts closed under the
differential is a map to the coproduct of the parts in the homotopy category.  Out of a compact
object it is therefore determined on finitely many parts, so it is homotopic to a map supported
on them.

## Main results

* `DerivedGeometry.SemifreeModule.isHomotopicTo_of_parts`: maps homotopic on each part are
  homotopic.
* `DerivedGeometry.isSmall_of_isCardinalCompact`: compact modules are small.
-/

universe u v w

open CategoryTheory Opposite Simplicial Limits InfinityCat

namespace DerivedGeometry

open DGModule (IsHomotopicTo toHomCycle homCycleOfHom gradedHom homD homClass)

namespace SemifreeModule

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k} {P : SemifreeModule A} {J : Type w}
  {c : P.basis → J}

/-- A part of the generators is closed under the differential. -/
theorem isCellClosed_part (hc : ∀ i j, P.differential i j ≠ 0 → c j = c i) (a : J) :
    P.IsCellClosed {i | c i = a} := fun i j (hi : c i = a) h => (hc i j h).trans hi

/-- Maps out of a semifree module that are homotopic on each part are homotopic. -/
theorem isHomotopicTo_of_parts (hc : ∀ i j, P.differential i j ≠ 0 → c j = c i)
    {N : DGModule A} (f g : P.toDGModule ⟶ N)
    (h : ∀ a, IsHomotopicTo (cellIncl (isCellClosed_part hc a) ≫ f)
      (cellIncl (isCellClosed_part hc a) ≫ g)) :
    IsHomotopicTo f g := by
  choose G hG hGd using h
  rw [zero_add] at hG
  let v : P.basis → N.carrier := fun i =>
    G (c i) ((P.cellSub _ (isCellClosed_part hc (c i))).gen ⟨i, rfl⟩).val
  have hv : ∀ i, v i ∈ N.deg (P.degree i + 1) := fun i =>
    (hG (c i)).1 ((P.cellSub _ (isCellClosed_part hc (c i))).gen ⟨i, rfl⟩).mem
  let H := P.extendDeg 1 v
  have hH : H ∈ gradedHom P.toDGModule N 1 := extendDeg_mem 1 hv
  refine ⟨H, by simpa using hH, ?_⟩
  have hdH : homD P.toDGModule N (0 + 1) H ∈ gradedHom P.toDGModule N 0 := by
    simpa using DGModule.homD_mem _ _ hH
  refine AddMonoidHom.ext fun x => apply_congr hdH
    (sub_mem (toHomCycle f).2.1 (toHomCycle g).2.1) x fun i _ => ?_
  -- on the part of a generator
  let hS := isCellClosed_part hc (c i)
  let ι := cellIncl hS
  have hι : H.comp (toHomCycle ι).1 = G (c i) := AddMonoidHom.ext fun y =>
    apply_congr (by simpa using DGModule.comp_mem_gradedHom hH (toHomCycle ι).2.1) (hG (c i)) y
      fun j _ => by
        obtain ⟨j, hj : c j = c i⟩ := j
        change H ((cellIncl hS).toLinearMap ((P.cellSub _ hS).gen ⟨j, hj⟩).val) = _
        rw [cellIncl, mapBasis_gen]
        refine (extendDeg_gen 1 v j).trans ?_
        have key : ∀ (a : J) (ha : c j = a),
            G (c j) ((P.cellSub _ (isCellClosed_part hc (c j))).gen ⟨j, rfl⟩).val =
              G a ((P.cellSub _ (isCellClosed_part hc a)).gen ⟨j, ha⟩).val := by
          rintro a rfl
          rfl
        exact key (c i) hj
  have hd := hGd (c i)
  rw [zero_add] at hd
  have he : (homD P.toDGModule N 1 H).comp (toHomCycle ι).1 =
      (toHomCycle (ι ≫ f)).1 - (toHomCycle (ι ≫ g)).1 := by
    have h₁ := DGModule.homD_comp (M := (P.cellSub _ hS).toDGModule) (P := N) 1 0 H
      (toHomCycle ι).1
    rw [show homD (P.cellSub _ hS).toDGModule P.toDGModule 0 (toHomCycle ι).1 = 0 from
        (toHomCycle ι).2.2, AddMonoidHom.comp_zero, smul_zero, add_zero, hι,
      show (0 : ℤ) + 1 = 1 from rfl, hd] at h₁
    exact h₁.symm
  have hi := DFunLike.congr_fun he ((P.cellSub _ hS).gen ⟨i, rfl⟩).val
  have hgen : ι.toLinearMap ((P.cellSub _ hS).gen ⟨i, rfl⟩).val = (P.gen i).val :=
    mapBasis_gen (M := P.cellSub _ hS) _ _ _ _
  change homD P.toDGModule N 1 H (ι.toLinearMap _) =
    f.toLinearMap (ι.toLinearMap _) - g.toLinearMap (ι.toLinearMap _) at hi
  rwa [hgen] at hi

/-- Maps on the parts give a map on the whole. -/
theorem exists_hom_of_parts (hc : ∀ i j, P.differential i j ≠ 0 → c j = c i) {N : DGModule A}
    (g : ∀ a, (P.cellSub _ (isCellClosed_part hc a)).toDGModule ⟶ N) :
    ∃ ψ : P.toDGModule ⟶ N, ∀ a, cellIncl (isCellClosed_part hc a) ≫ ψ = g a := by
  let v : P.basis → N.carrier := fun i =>
    (g (c i)).toLinearMap ((P.cellSub _ (isCellClosed_part hc (c i))).gen ⟨i, rfl⟩).val
  have hv : ∀ (a : J) (i : (P.cellSub _ (isCellClosed_part hc a)).basis),
      (g a).toLinearMap ((P.cellSub _ (isCellClosed_part hc a)).gen i).val = v i.1 := by
    rintro a ⟨i, rfl⟩
    rfl
  refine ⟨P.lift v (fun i => (g (c i)).map_mem
    ((P.cellSub _ (isCellClosed_part hc (c i))).gen_mem ⟨i, rfl⟩)) fun i => ?_,
    fun a => (P.cellSub _ (isCellClosed_part hc a)).hom_ext fun i => ?_⟩
  · refine ((P.cellSub _ (isCellClosed_part hc (c i))).d_apply_gen (g (c i)) ⟨i, rfl⟩).trans ?_
    rw [← (isCellClosed_part hc (c i)).mapDomain_subtypeDomain ⟨i, rfl⟩, extend, extend,
      Finsupp.linearCombination_mapDomain]
    exact congrArg (fun w => Finsupp.linearCombination A.carrier w _) (funext (hv (c i)))
  · rw [DGModule.comp_apply, show (cellIncl (isCellClosed_part hc a)).toLinearMap _ =
      (P.gen i.1).val from mapBasis_gen (M := P.cellSub _ (isCellClosed_part hc a)) _ _ _ _,
      lift_gen]
    exact (hv a i).symm

/-- The projection to some of the parts. -/
theorem exists_partProj (hc : ∀ i j, P.differential i j ≠ 0 → c j = c i) (t : Set J) :
    ∃ q : P.toDGModule ⟶ P.toDGModule,
      (∀ a ∈ t, cellIncl (isCellClosed_part hc a) ≫ q = cellIncl (isCellClosed_part hc a)) ∧
        ∀ x i, c i ∉ t → combMap q x i = 0 := by
  classical
  obtain ⟨q, hq⟩ := exists_hom_of_parts hc
    fun a => if a ∈ t then cellIncl (isCellClosed_part hc a) else 0
  refine ⟨q, fun a ha => (hq a).trans (if_pos ha), fun x i hi => ?_⟩
  have hgen : ∀ j, c j ∈ t → q.toLinearMap (P.gen j).val = (P.gen j).val := fun j hj => by
    have := congrArg (fun z => z.toLinearMap
      ((P.cellSub _ (isCellClosed_part hc (c j))).gen ⟨j, rfl⟩).val) ((hq (c j)).trans (if_pos hj))
    rwa [DGModule.comp_apply, show (cellIncl (isCellClosed_part hc (c j))).toLinearMap _ =
      (P.gen j).val from mapBasis_gen (M := P.cellSub _ (isCellClosed_part hc (c j))) _ _ _ _]
      at this
  have hgen₀ : ∀ j, c j ∉ t → q.toLinearMap (P.gen j).val = 0 := fun j hj => by
    have := congrArg (fun z => z.toLinearMap
      ((P.cellSub _ (isCellClosed_part hc (c j))).gen ⟨j, rfl⟩).val) ((hq (c j)).trans (if_neg hj))
    rwa [DGModule.comp_apply, show (cellIncl (isCellClosed_part hc (c j))).toLinearMap _ =
      (P.gen j).val from mapBasis_gen (M := P.cellSub _ (isCellClosed_part hc (c j))) _ _ _ _]
      at this
  change combMap q x i = 0
  rw [show combMap q x = P.extend P.toDGModule (fun j => q.toLinearMap (P.gen j).val) x from
    P.apply_eq_extend q x, extend, Finsupp.linearCombination_apply, Finsupp.sum]
  refine (Finsupp.finsetSum_apply x.support
    (fun j => x j • (q.toLinearMap (P.gen j).val : P.basis →₀ A.carrier)) i).trans
      (Finset.sum_eq_zero fun j _ => ?_)
  change x j * combMap q (P.gen j).val i = 0
  by_cases hj : c j ∈ t
  · rw [show combMap q (P.gen j).val = Finsupp.single j 1 from hgen j hj,
      Finsupp.single_eq_of_ne fun e : i = j => hi (e ▸ hj), mul_zero]
  · rw [show combMap q (P.gen j).val = 0 from hgen₀ j hj, Finsupp.zero_apply, mul_zero]

end SemifreeModule

variable {k : Type u} [CommRing k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- A module without generators is zero in the homotopy category. -/
theorem isZero_moduleObject_of_isEmpty (Z : SemifreeModule R.1.obj) [IsEmpty Z.basis] :
    IsZero (SSet.hoObj (moduleObject R Z)) := by
  have h₁ : ∀ (M : SemifreeModule R.1.obj) (g g' : Z.toDGModule ⟶ M.toDGModule), g = g' :=
    fun M g g' => Z.hom_ext fun i => isEmptyElim i
  have h₂ : ∀ (M : SemifreeModule R.1.obj) (g g' : M.toDGModule ⟶ Z.toDGModule), g = g' :=
    fun M g g' => DGModule.hom_ext fun _ => Finsupp.ext fun i : Z.basis => isEmptyElim i
  refine ⟨fun Y => ?_, fun Y => ?_⟩ <;> obtain ⟨⟨y⟩⟩ := Y <;>
    obtain ⟨M, rfl⟩ := exists_eq_moduleObject (R := R) y
  · refine ⟨⟨⟨moduleClass 0⟩, fun f => ?_⟩⟩
    obtain ⟨g, rfl⟩ := exists_moduleClass_eq (R := R) (P := Z) (Q := M) f
    exact congrArg moduleClass (h₁ M g 0)
  · refine ⟨⟨⟨moduleClass 0⟩, fun f => ?_⟩⟩
    obtain ⟨g, rfl⟩ := exists_moduleClass_eq (R := R) (P := M) (Q := Z) f
    exact congrArg moduleClass (h₂ M g 0)

variable [Algebra ℚ k]

theorem moduleClass_eq_iff {P Q : SemifreeModule R.1.obj} {f g : P.toDGModule ⟶ Q.toDGModule} :
    moduleClass (R := R) f = moduleClass g ↔ IsHomotopicTo f g :=
  homMk_chainMapEdge_eq_iff.trans QuotientAddGroup.eq_iff_sub_mem

/-- A compact module is small. -/
theorem isSmall_of_isCardinalCompact (hC : SSet.IsCocomplete.{u} (moduleCategory R))
    {Q : SemifreeModule R.1.obj}
    (hQ : SSet.IsCardinalCompact.{u} Cardinal.aleph0.{u} (moduleObject R Q)) :
    Q.IsSmall := by
  classical
  intro P J c hc f
  have := quasicategory_moduleCategory R
  let X : J → SemifreeModule R.1.obj := fun a =>
    P.cellSub _ (SemifreeModule.isCellClosed_part hc a)
  let incl : ∀ a, (X a).toDGModule ⟶ P.toDGModule := fun a =>
    SemifreeModule.cellIncl (SemifreeModule.isCellClosed_part hc a)
  let Z : SemifreeModule R.1.obj := P.cellSub ∅ fun i j hi _ => absurd hi (Set.notMem_empty i)
  have : IsEmpty Z.basis := Subtype.isEmpty_false
  obtain ⟨h, y, hh, hp, hfin⟩ := DiscreteDiagram.exists_isColimitCocone_finitelySupported.{u}
    hC (isZero_moduleObject_of_isEmpty Z)
    (DiscreteDiagram.hom fun s : ULift.{u + 1} J => moduleObject R (X s.down))
  obtain ⟨Y, rfl⟩ := exists_eq_moduleObject y
  obtain ⟨L⟩ := DiscreteDiagram.nonempty_isColimit_cofan hh
  have hsrc : ∀ s, SSet.hoObj (moduleObject R (X s.down)) =
      SSet.hoObj ((SSet.ι₀ ≫ h).app (op ⦋0⦌) s) := fun s => by
    rw [hp, DiscreteDiagram.hom_app_zero]
  choose g hg using fun a : J => exists_moduleClass_eq (eqToHom (hsrc ⟨a⟩) ≫
    SSet.Truncated.HomotopyCategory.homMk (DiscreteDiagram.leg hh ⟨a⟩).toTruncated)
  -- the comparison maps
  let φ₀ : SSet.hoObj (moduleObject R Y) ⟶ SSet.hoObj (moduleObject R P) :=
    L.desc (Cofan.mk (SSet.hoObj (moduleObject R P)) fun s =>
      eqToHom (hsrc s).symm ≫ moduleClass (incl s.down))
  have hfac : ∀ s, SSet.Truncated.HomotopyCategory.homMk (DiscreteDiagram.leg hh s).toTruncated ≫
      φ₀ = eqToHom (hsrc s).symm ≫ moduleClass (incl s.down) := fun s => L.fac _ ⟨s⟩
  obtain ⟨φ, hφ⟩ := exists_moduleClass_eq φ₀
  have hgφ : ∀ a, IsHomotopicTo (g a ≫ φ) (incl a) := fun a => moduleClass_eq_iff.1 <|
    (moduleClass_comp _ _).symm.trans <| (congrArg₂ (· ≫ ·) (hg a) hφ).trans <|
      (Category.assoc _ _ _).trans <| (congrArg (eqToHom (hsrc ⟨a⟩) ≫ ·) (hfac ⟨a⟩)).trans <|
        (Category.assoc _ _ _).symm.trans <| by
          rw [eqToHom_trans, eqToHom_refl]
          exact Category.id_comp _
  obtain ⟨ψ, hψ⟩ := SemifreeModule.exists_hom_of_parts hc g
  have hψφ : IsHomotopicTo (ψ ≫ φ) (𝟙 P.toDGModule) :=
    SemifreeModule.isHomotopicTo_of_parts hc _ _ fun a => by
      rw [← Category.assoc, hψ a, Category.comp_id]
      exact hgφ a
  have hfψ : moduleClass (R := R) f = moduleClass (f ≫ ψ) ≫ φ₀ :=
    calc moduleClass f = moduleClass (f ≫ 𝟙 P.toDGModule) := by rw [Category.comp_id]
      _ = moduleClass f ≫ moduleClass (𝟙 P.toDGModule) := (moduleClass_comp _ _).symm
      _ = moduleClass f ≫ moduleClass (ψ ≫ φ) :=
        congrArg (moduleClass f ≫ ·) (moduleClass_eq_iff.2 hψφ).symm
      _ = moduleClass (f ≫ ψ ≫ φ) := moduleClass_comp _ _
      _ = moduleClass ((f ≫ ψ) ≫ φ) := by rw [Category.assoc]
      _ = moduleClass (f ≫ ψ) ≫ moduleClass φ := (moduleClass_comp _ _).symm
      _ = moduleClass (f ≫ ψ) ≫ φ₀ := congrArg (_ ≫ ·) hφ
  -- finitely many parts suffice
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (moduleClass (R := R) (f ≫ ψ))
  obtain ⟨s, V, m₁, l, hml, hl⟩ := hfin _ hQ e
  let t : Finset J := s.image ULift.down
  obtain ⟨q, hq, hq₀⟩ := SemifreeModule.exists_partProj hc (t : Set J)
  have hlφ := hl _ φ₀ (φ₀ ≫ moduleClass q) fun a ha => by
    refine (hfac a).trans (Eq.trans ?_ (Category.assoc _ _ _))
    refine Eq.trans ?_ (congrArg (· ≫ moduleClass q) (hfac a)).symm
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg (eqToHom (hsrc a).symm ≫ ·) ?_
    refine Eq.trans ?_ (moduleClass_comp _ _).symm
    rw [hq a.down (Finset.mem_image_of_mem ULift.down ha)]
  refine ⟨t, ((f ≫ ψ) ≫ φ) ≫ q, moduleClass_eq_iff.1 ?_, fun x i hi => hq₀ _ i hi⟩
  have hfψq : moduleClass (R := R) (f ≫ ψ) ≫ φ₀ =
      moduleClass (R := R) (f ≫ ψ) ≫ φ₀ ≫ moduleClass q :=
    ((congrArg (· ≫ φ₀) (he.symm.trans hml.symm)).trans (Category.assoc _ _ _)).trans
      ((congrArg (m₁ ≫ ·) hlφ).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ φ₀ ≫ moduleClass q) (hml.trans he))))
  refine hfψ.trans (hfψq.trans ?_)
  refine (congrArg (moduleClass (R := R) (f ≫ ψ) ≫ ·)
    (congrArg (· ≫ moduleClass q) hφ.symm)).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ moduleClass q) (moduleClass_comp _ _)).trans (moduleClass_comp _ _))

end DerivedGeometry
