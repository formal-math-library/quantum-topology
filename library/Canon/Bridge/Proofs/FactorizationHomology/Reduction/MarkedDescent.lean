/-
Descent of cocones from first-marked families to unions of marked discs.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.FusionDescent
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedFusionLift
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedReading
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedShrink
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedUnions

/-!
# Descent along the fusion of marked discs

A union of marked discs with one marked point is the fusion of the marked plane and planes.  So,
for a symmetric monoidal functor on marked surfaces, a cocone with legs of several variables on
the families `(markedPlane, plane, …, plane)` over a marked surface descends to a cocone on the
unions of marked discs over it.

* `Bridge.markedFusionSystem`: these fusions.
* `Bridge.IsUnaryLeg`, `Bridge.bijective_fuseMap`, `Bridge.isUnaryLeg_comp`: the class of legs.
* `Bridge.exists_markedDescent`: the descended cocone; `SliceCocone.ofForall` moves it to all
  unions of marked discs.
-/

universe uE vE w vC uC vC' uC' u

open CategoryTheory Simplicial Opposite InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

namespace DiskFunctor

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {C' : Type uC'} [Category.{vC'} C'] [∀ X Y : C', TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {hC' : ContinuousComp C'} {P : C → Prop} {P' P'' : C' → Prop}
  {F : DiskFunctor.{w, w + 1} hC P} {Φ : C' ⥤ C}
  {hΦ : ∀ X Y : C', Continuous fun f : X ⟶ Y => Φ.map f}
  {hP' : ∀ X, P' X → P (Φ.obj X)} {hP'' : ∀ X, P'' X → P (Φ.obj X)}
  {E : Type uE} [Category.{vE} E]

/-- A cocone on a property is one on any property of which every object over the vertex has the
first. -/
def SliceCocone.ofForall {M : C'} (G : (F.comap (hC := hC') Φ hΦ hP').SliceCocone M E)
    (h : ∀ D : {D : C' // P'' D}, (D.1 ⟶ M) → P' D.1) :
    (F.comap (hC := hC') Φ hΦ hP'').SliceCocone M E where
  leg D f := G.leg ⟨D.1, h D f⟩ f
  cell {D D'} a f' f w := G.cell (D := ⟨D.1, h D f⟩) (D' := ⟨D'.1, h D' f'⟩) a f' f w
  cell_comp {D D' D''} a b c f'' f' f hc h₁ h₂ h₃ x :=
    G.cell_comp (D := ⟨D.1, h D f⟩) (D' := ⟨D'.1, h D' f'⟩) (D'' := ⟨D''.1, h D'' f''⟩) a b c
      f'' f' f hc h₁ h₂ h₃ x

end DiskFunctor

open MarkedPointSurface DiskFunctor

/-- A union of marked and unmarked planes with exactly one mark. -/
def IsOneMarkedDiscs (X : CoveredSurface.{u}) : Prop :=
  X.marked.IsDiskUnion ∧ ∃ q, X.marked.marks = {q}

/-- The families `(markedPlane, plane, …, plane)`. -/
def IsFirstMarkedFamily (X : coveringClass.{u}.Wide) : Prop :=
  0 < X.fam.1 ∧ Mkd2Op.IsFirstMarked X.fam

theorem IsFirstMarkedFamily.connectedSpace {X : coveringClass.{u}.Wide}
    (h : IsFirstMarkedFamily X) (i : Fin X.fam.1) : ConnectedSpace (X.fam.2 i).surface :=
  connectedSpace_of_eq_plane_or (by rw [h.2 i]; split <;> simp)

/-- A surface over a surface with one mark has one mark. -/
theorem exists_marks_eq_singleton {D M : CoveredSurface.{u}} (f : D ⟶ M) {q : M.marked.surface}
    (hq : M.marked.marks = {q}) : ∃ x, D.marked.marks = {x} := by
  obtain ⟨x, hx⟩ := f.2 q (hq ▸ Finset.mem_singleton_self q)
  refine ⟨x, Finset.ext fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
  · exact Finset.mem_singleton.2 (Surface.Hom.injective f.1.1
      ((Finset.mem_singleton.1 (hq ▸ (f.1.2 y).2 hy)).trans hx.symm))
  · obtain rfl := Finset.mem_singleton.1 hy
    exact (f.1.2 y).1 ((congrArg (· ∈ M.marked.marks) hx).mpr (hq ▸ Finset.mem_singleton_self q))

/-- A union of marked discs over a surface with one mark has one mark. -/
theorem isOneMarkedDiscs_of_hom {D M : CoveredSurface.{u}} (hD : D.marked.IsDiskUnion)
    (f : D ⟶ M) {q : M.marked.surface} (hq : M.marked.marks = {q}) : IsOneMarkedDiscs D :=
  ⟨hD, exists_marks_eq_singleton f hq⟩

/-- The fusion of the marked plane and planes onto a union with one mark. -/
theorem exists_fuse (D : CoveredSurface.{w + 1}) (hD : IsOneMarkedDiscs D) :
    ∃ (A : {A : coveringClass.{w + 1}.Wide // IsFirstMarkedFamily A})
      (F : A.1 ⟶ coveredSingle.obj D), IsFusion F.1 := by
  obtain ⟨hD, q, hq⟩ := hD
  obtain ⟨A, F, hF, hA, hA'⟩ := exists_isFusion_isFirstMarked hD hq
  exact ⟨⟨⟨A⟩, hA, hA'⟩, ⟨F, hF.coversMarks⟩, hF⟩

/-- **The fusions of first-marked families.** -/
def markedFusionSystem :
    FusionSystem coveredSingle.{w} IsOneMarkedDiscs.{w + 1} IsFirstMarkedFamily.{w + 1} where
  src D := (exists_fuse D.1 D.2).choose
  fuse D := (exists_fuse D.1 D.2).choose_spec.choose
  existsUnique_lift {D D'} a := by
    have hF' := (exists_fuse D'.1 D'.2).choose_spec.choose_spec
    have hX := (exists_fuse D.1 D.2).choose.2.connectedSpace
    obtain ⟨l, hl, huniq⟩ := hF'.existsUnique_comp_eq
      ((exists_fuse D.1 D.2).choose_spec.choose ≫ coveredSingle.map a).1 hX
    refine ⟨⟨l, coversMarks_of_comp_of_exists_index hF'.exists_index ?_⟩,
      FamClass.wide_ext hl, fun l' hl' => FamClass.wide_ext (huniq l'.1 (congrArg Subtype.val hl'))⟩
    rw [hl]
    exact ((exists_fuse D.1 D.2).choose_spec.choose ≫ coveredSingle.map a).2

theorem isFusion_fuse (D : {D : CoveredSurface.{w + 1} // IsOneMarkedDiscs D}) :
    IsFusion (markedFusionSystem.fuse D).1 :=
  (exists_fuse D.1 D.2).choose_spec.choose_spec

/-- The fusions followed by a map use every member. -/
theorem index_fuse_comp (D : {D : CoveredSurface.{w + 1} // IsOneMarkedDiscs D})
    {M : CoveredSurface.{w + 1}} (f : D.1 ⟶ M) (i : Fin (markedFusionSystem.src D).1.fam.1) :
    Fam.Hom.index (markedFusionSystem.fuse D ≫ coveredSingle.map f).1 i = some (0 : Fin 1) := by
  obtain ⟨j, hj⟩ := (isFusion_fuse D).exists_index i
  rw [index_comp_coveredSingle, hj]
  exact congrArg some (Subsingleton.elim (α := Fin 1) _ _)

section Legs

open PrTensor PrTensor.PrOp.Fam

variable {k : Type w} [Field k] (𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k) (T : Pr.{w, w, w + 1} k)

/-- A functor of all the variables that is cocontinuous and linear in each. -/
def IsUnaryLeg (X : {_X : coveringClass.{w + 1}.Wide // True})
    (Φ : (markedReading 𝔾).obj X ⥤ (PrOp.Fam.single T).total) : Prop :=
  ∃ h : readObj (markedData 𝔾) X ⟶ PrOp.Fam.single T,
    (∀ i, PrOp.Fam.Hom.index h i = some (0 : Fin 1)) ∧ PrOp.Fam.Hom.functor h = Φ

variable {𝔾 T}

theorem index_readHom_bind (h𝔾 : 𝔾 ≫ PrOp.proj k = (Mkd2Op.{w + 1}).2)
    {X Y : {_X : coveringClass.{w + 1}.Wide // True}} (f : X.1 ⟶ Y.1)
    (hf : ∀ i, OperadicNerve.Fam.Hom.index f.1 i ≠ none) :
    (fun i => (PrOp.Fam.Hom.index (readHom (markedData 𝔾) f) i).bind
      fun _ => some (0 : Fin 1)) = fun _ => some (0 : Fin 1) :=
  funext fun i => by
    rcases hi : PrOp.Fam.Hom.index (readHom (markedData 𝔾) f) i with _ | j
    · exact absurd hi (index_readHom_ne_none (markedData_proj h𝔾) f hf i)
    · rfl

/-- The reading of a fusion has universal coordinates. -/
theorem isUniversalHom_readHom (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrOp.proj k) 𝔾)
    {X Y : {_X : coveringClass.{w + 1}.Wide // True}} (f : X.1 ⟶ Y.1) (hf : IsFusion f.1) :
    IsUniversalHom (readHom (markedData 𝔾) f) :=
  hf.isUniversalHom hG _ ((congrArg (fun F : _ ⟶ PrOp.{w} k =>
    F.app (op ⦋1⦌) (partEdge (P := coveringPart.{w}) f).edge) (CellMap.toHom_ofHom 𝔾)).symm.trans
      ((markedData 𝔾).toHom_app_edge (partEdge (P := coveringPart.{w}) f)))

/-- A morphism of singles before a leg gives a leg. -/
theorem isUnaryLeg_comp (h𝔾 : 𝔾 ≫ PrOp.proj k = (Mkd2Op.{w + 1}).2)
    {D D' : CoveredSurface.{w + 1}} (a : D ⟶ D')
    {G : (markedReading 𝔾).obj ⟨coveredSingle.obj D', trivial⟩ ⥤ (PrOp.Fam.single T).total}
    (hG : IsUnaryLeg 𝔾 T _ G) :
    IsUnaryLeg 𝔾 T ⟨coveredSingle.obj D, trivial⟩
      (((markedReading 𝔾).map ⟨coveredSingle.obj D, trivial⟩
        ⟨coveredSingle.obj D', trivial⟩).obj ⟨coveredSingle.map a⟩ ⋙ G) := by
  obtain ⟨h, hi, rfl⟩ := hG
  let X : {_X : coveringClass.{w + 1}.Wide // True} := ⟨coveredSingle.obj D, trivial⟩
  let Y : {_X : coveringClass.{w + 1}.Wide // True} := ⟨coveredSingle.obj D', trivial⟩
  refine ⟨readHom (markedData 𝔾) (X := X) (Y := Y) (coveredSingle.map a) ≫ h, fun i => ?_, rfl⟩
  refine (congrFun ((PrOp.Fam.indexFunctor k).map_comp
    (readHom (markedData 𝔾) (X := X) (Y := Y) (coveredSingle.map a)) h) i).trans ?_
  refine (congrArg (Option.bind _) (funext hi)).trans
    (congrFun (index_readHom_bind h𝔾 (X := X) (Y := Y) (coveredSingle.map a) fun j => ?_) i)
  rw [index_coveredSingle_map a j]
  exact Option.some_ne_none _

/-- Composition with the functor of a fusion is bijective on the maps between legs. -/
theorem bijective_fuseMap (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrOp.proj k) 𝔾)
    (D : {D : CoveredSurface.{w + 1} // IsOneMarkedDiscs D})
    {G G' : (markedReading 𝔾).obj (comapObj coveredSingle (fun _ _ => trivial) D) ⥤
      (PrOp.Fam.single T).total}
    (h : IsUnaryLeg 𝔾 T _ G) (h' : IsUnaryLeg 𝔾 T _ G') :
    Function.Bijective fun η : G ⟶ G' => Functor.whiskerLeft
      (markedFusionSystem.fuseMap (markedReading 𝔾) (fun _ _ => trivial) (fun _ _ => trivial) D)
        η := by
  obtain ⟨g, hg, rfl⟩ := h
  obtain ⟨g', hg', rfl⟩ := h'
  exact (isUniversalHom_readHom hG
    (X := comapObj (𝟭 _) (fun _ _ => trivial) (markedFusionSystem.src D))
    (Y := comapObj coveredSingle (fun _ _ => trivial) D) (markedFusionSystem.fuse D)
    (isFusion_fuse D)).bijective_whiskerLeft g g' (funext fun i => (hg i).trans (hg' i).symm)

/-- **Descent to unions of marked discs**: a cocone on the first-marked families over a marked
surface, with legs of several variables at the morphisms that use every member, gives one on the
unions of marked discs with one mark, with the same values at the fusions. -/
theorem exists_markedDescent (h𝔾 : 𝔾 ≫ PrOp.proj k = (Mkd2Op.{w + 1}).2)
    (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrOp.proj k) 𝔾) (M : CoveredSurface.{w + 1})
    (hId : ∀ X Y : coveringClass.{w + 1}.Wide, Continuous fun f : X ⟶ Y => (𝟭 _).map f)
    (G₀ : ((markedReading 𝔾).comap (hC := coveringClass.continuous_comp) (𝟭 _) hId
      (P := IsFirstMarkedFamily) fun _ _ => trivial).SliceCocone (coveredSingle.obj M)
        (PrOp.Fam.single T).total)
    (hleg : ∀ (X : {X : coveringClass.{w + 1}.Wide // IsFirstMarkedFamily X})
      (f : X.1 ⟶ coveredSingle.obj M),
      (∀ i, OperadicNerve.Fam.Hom.index f.1 i = some (0 : Fin 1)) →
        IsUnaryLeg 𝔾 T ⟨X.1, trivial⟩ (G₀.leg X f)) :
    ∃ (G : ((markedReading 𝔾).comap (hC := CoveredSurface.continuous_comp) coveredSingle
        continuous_coveredSingle_map (P := IsOneMarkedDiscs) fun _ _ => trivial).SliceCocone M
          (PrOp.Fam.single T).total)
      (e : ∀ D f, markedFusionSystem.fuseMap (markedReading 𝔾) (fun _ _ => trivial)
          (fun _ _ => trivial) D ⋙ G.leg D f ≅
        G₀.leg (markedFusionSystem.src D) (markedFusionSystem.fuse D ≫ coveredSingle.map f)),
      (∀ D f, IsUnaryLeg 𝔾 T (comapObj coveredSingle (fun _ _ => trivial) D) (G.leg D f)) ∧
        ∀ {D D' : {D : CoveredSurface.{w + 1} // IsOneMarkedDiscs D}} (a : D.1 ⟶ D'.1)
          (f' : D'.1 ⟶ M) (f : D.1 ⟶ M) (w : a ≫ f' = f) (x),
          (G.cell a f' f w).hom.app ((markedFusionSystem.fuseMap (markedReading 𝔾)
              (fun _ _ => trivial) (fun _ _ => trivial) D).obj x) =
            (e D f).hom.app x ≫
              (G₀.cell (markedFusionSystem.lift a) _ _
                (markedFusionSystem.lift_comp_map w)).hom.app x ≫
              (e D' f').inv.app _ ≫ (G.leg D' f').map (((markedReading 𝔾).squareIso
                (X := comapObj (𝟭 _) (fun _ _ => trivial) (markedFusionSystem.src D))
                (X' := comapObj (𝟭 _) (fun _ _ => trivial) (markedFusionSystem.src D'))
                (Y := comapObj coveredSingle (fun _ _ => trivial) D)
                (Y' := comapObj coveredSingle (fun _ _ => trivial) D')
                (markedFusionSystem.lift a) (markedFusionSystem.fuse D')
                (markedFusionSystem.fuse D) (coveredSingle.map a)
                (markedFusionSystem.lift_comp a)).hom.app x) := by
  refine markedFusionSystem.exists_descent (markedReading 𝔾) continuous_coveredSingle_map
    (fun _ _ => trivial) hId (fun _ _ => trivial) M G₀
    (fun D => IsUnaryLeg 𝔾 T (comapObj coveredSingle (fun _ _ => trivial) D))
    (fun D {_ _} => bijective_fuseMap hG D) (fun {_ _} a {_} => isUnaryLeg_comp h𝔾 a) fun D f => ?_
  let X : {_X : coveringClass.{w + 1}.Wide // True} :=
    comapObj (𝟭 _) (fun _ _ => trivial) (markedFusionSystem.src D)
  let Y : {_X : coveringClass.{w + 1}.Wide // True} :=
    comapObj coveredSingle (fun _ _ => trivial) D
  obtain ⟨h, hi, hh⟩ := hleg _ (markedFusionSystem.fuse D ≫ coveredSingle.map f)
    (index_fuse_comp D f)
  have hfuse : ∀ i, OperadicNerve.Fam.Hom.index (markedFusionSystem.fuse D).1 i ≠ none :=
    fun i e => by
      obtain ⟨j, hj⟩ := (isFusion_fuse D).exists_index i
      exact Option.some_ne_none j (hj.symm.trans e)
  obtain ⟨g, hg, ⟨e⟩⟩ := (isUniversalHom_readHom hG (X := X) (Y := Y)
    (markedFusionSystem.fuse D) (isFusion_fuse D)).exists_comp_iso h (fun _ => some (0 : Fin 1))
    ((funext hi).trans
      (index_readHom_bind h𝔾 (X := X) (Y := Y) (markedFusionSystem.fuse D) hfuse).symm)
  exact ⟨_, ⟨g, fun i => congrFun hg i, rfl⟩, ⟨e ≪≫ eqToIso hh⟩⟩

end Legs

end FactorizationHomology.Bridge

end
