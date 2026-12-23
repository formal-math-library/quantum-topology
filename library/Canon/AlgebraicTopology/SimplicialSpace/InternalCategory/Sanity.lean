import Canon.AlgebraicTopology.SimplicialSpace.InternalCategory
import Canon.Lemmas.HigherCat.PathSpaceRetract
import Canon.Lemmas.SSet.CodiscreteHomotopy

universe u

open CategoryTheory Limits Opposite Simplicial HomotopicalAlgebra

namespace CategoryTheory.InternalCategory.Sanity

/-- The discrete internal category on a simplicial set `S` (`obj = mor = S`, all structure
maps identities). -/
noncomputable def discrete (S : SSet.{u}) : InternalCategory SSet.{u} where
  obj := S
  mor := S
  src := 𝟙 S
  tgt := 𝟙 S
  ident := 𝟙 S
  comp := pullback.fst (𝟙 S) (𝟙 S)
  ident_src := Category.id_comp _
  ident_tgt := Category.id_comp _
  comp_src := rfl
  comp_tgt := pullback.condition
  id_comp := by simp [pullback.lift_fst]
  comp_id := by simp [pullback.lift_fst]
  assoc := by simp [pullback.lift_fst]

/-- The space of 0-simplices of the nerve is the object space: `(N X)_0` at level `k` is in
bijection with `X.obj` at level `k`.
Catalogue: qt-con-nerve-functor-from-internal-categories-to-simplicial-spaces. -/
theorem nerveFunctor_obj_zero (X : InternalCategory SSet.{u}) (k : ℕ) :
    Nonempty ((((nerveFunctor.obj X).obj (op ⦋0⦌)).obj (op ⦋k⦌)) ≃
      X.obj.obj (op ⦋k⦌)) :=
  ⟨nerveEquiv.trans (SSet.yonedaEquiv (X := X.obj) (n := ⦋k⦌))⟩

/-- A `k`-simplex `f` of the morphism space is a 1-chain of the nerve whose face `d₁` (its source
vertex) is `src ∘ f` and whose face `d₀` (its target vertex) is `tgt ∘ f`.
Catalogue: qt-con-nerve-functor-from-internal-categories-to-simplicial-spaces. -/
theorem nerveFunctor_faces_one (X : InternalCategory SSet.{u}) (k : ℕ) (f : Δ[k] ⟶ X.mor) :
    ∃ σ : ((nerveFunctor.obj X).obj (op ⦋1⦌)).obj (op ⦋k⦌),
      (nerveEquiv (((nerveFunctor.obj X).δ 1).app (op ⦋k⦌) σ)).hom = f ≫ X.src ∧
      (nerveEquiv (((nerveFunctor.obj X).δ 0).app (op ⦋k⦌) σ)).hom = f ≫ X.tgt :=
  ⟨ComposableArrows.mk₁ (⟨f, rfl, rfl⟩ :
    (Points.mk (f ≫ X.src) : X.Points Δ[k]) ⟶ Points.mk (f ≫ X.tgt)), rfl, rfl⟩

/-- In the discrete internal category there is at most one morphism between two
`T`-points. -/
instance (S : SSet.{u}) (T : SSet.{u}) (x y : (discrete S).Points T) :
    Subsingleton (x ⟶ y) :=
  ⟨fun a b => Subtype.ext ((Category.comp_id a.1).symm.trans
    (a.2.1.trans (b.2.1.symm.trans (Category.comp_id b.1))))⟩

/-- Degenerate case: the nerve of the discrete internal category on `S` is constant at `S` in
the chain direction, `((N (discrete S))_m)_k ≃ S_k` for every `m`: a chain of composable
morphisms is determined by its first object.
Catalogue: qt-con-nerve-functor-from-internal-categories-to-simplicial-spaces. -/
theorem nerveFunctor_discrete (S : SSet.{u}) (m k : ℕ) :
    Nonempty ((((nerveFunctor.obj (discrete S)).obj (op ⦋m⦌)).obj (op ⦋k⦌)) ≃
      S.obj (op ⦋k⦌)) :=
  ⟨{ toFun σ := SSet.yonedaEquiv (X := S) (n := ⦋k⦌) (Points.hom (X := discrete S)
        ((σ : ComposableArrows ((discrete S).Points Δ[k]) m).obj 0))
     invFun s := (Functor.const _).obj (Points.mk (X := discrete S) (SSet.yonedaEquiv.symm s))
     left_inv σ := by
       let F : ComposableArrows ((discrete S).Points Δ[k]) m := σ
       have h (i : Fin (m + 1)) : F.obj i = F.obj 0 := by
         obtain ⟨f, h₀, h₁⟩ := F.map (homOfLE (Fin.zero_le i))
         exact (h₁.symm.trans (Category.comp_id f).symm).trans
           ((Category.comp_id f).trans h₀)
       have e : F = (Functor.const _).obj (F.obj 0) :=
         ComposableArrows.ext h fun _ _ => Subsingleton.elim _ _
       show (Functor.const _).obj (Points.mk (SSet.yonedaEquiv.symm
         (SSet.yonedaEquiv (F.obj 0).hom))) = F
       rw [Equiv.symm_apply_apply]
       exact e.symm
     right_inv s := SSet.yonedaEquiv.apply_symm_apply s }⟩

/-- In every transferred model structure, whatever the cofibrations of the target, identities are
cofibrations.
Catalogue: qt-con-transferred-model-structure-on-internal-categories. -/
theorem transfer_cofibration_id {C D : Type*} [Category C] [Category D]
    (M : ModelStructureClasses D) (F : C ⥤ D) (X : C) : (M.transfer F).cofibrations (𝟙 X) :=
  fun _ _ _ _ => inferInstance

/-- Transferring from the structure whose maps are all fibrations and none weak equivalences,
every map is a fibration and none is a weak equivalence.
Catalogue: qt-con-transferred-model-structure-on-internal-categories. -/
theorem transfer_created {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {X Y : C}
    (f : X ⟶ Y) :
    ((⟨⊥, ⊤, ⊤⟩ : ModelStructureClasses D).transfer F).fibrations f ∧
      ¬ ((⟨⊥, ⊤, ⊤⟩ : ModelStructureClasses D).transfer F).weakEquivalences f :=
  ⟨trivial, id⟩

/-- Identities of internal categories are cofibrations of the transferred Segal structure.
Catalogue: qt-con-transferred-model-structure-on-internal-categories. -/
theorem segalModelStructure_cofibration_id (X : InternalCategory SSet.{0}) :
    segalModelStructure.cofibrations (𝟙 X) :=
  fun _ _ _ _ => inferInstance

open MonoidalCategory in
/-- A homotopy precomposed with a map. -/
def homotopyPrecomp {X X' Y : SSet.{0}} (e : X' ⟶ X) {a b : X ⟶ Y} (H : SSet.Homotopy a b) :
    SSet.Homotopy (e ≫ a) (e ≫ b) where
  h := e ▷ Δ[1] ≫ H.h
  h₀ := by rw [SSet.ι₀_comp_assoc, SSet.Homotopy.h₀]; rfl
  h₁ := by rw [SSet.ι₁_comp_assoc, SSet.Homotopy.h₁]; rfl
  rel := by
    ext n ⟨⟨x, hx⟩, _⟩
    simp only [Subfunctor.bot_obj, Set.bot_eq_empty, Set.mem_empty_iff_false] at hx

/-- Isomorphisms of simplicial sets are weak equivalences. -/
theorem weakEquivalences_of_isIso {X Y : SSet.{0}} (f : X ⟶ Y) [IsIso f] :
    SSet.weakEquivalences f := by
  intro Z _
  refine ⟨fun g => ⟨inv f ≫ g, ?_⟩, fun h h' ⟨H⟩ => ?_⟩
  · simpa only [IsIso.hom_inv_id_assoc] using
      (⟨SSet.RelativeMorphism.Homotopy.refl _⟩ : Nonempty (SSet.Homotopy g g))
  · simpa only [IsIso.inv_hom_id_assoc] using (⟨homotopyPrecomp (inv f) H⟩ : Nonempty _)

attribute [local instance] Enriched.FunctorCategory.enrichedOrdinaryCategory in
/-- `Map(f, Z)` is an isomorphism when `f` is. -/
theorem isIso_mappingSpacePrecomp {J : Type} [SmallCategory J] {A B : J ⥤ SSet.{0}}
    (f : A ⟶ B) [IsIso f] (Z : J ⥤ SSet.{0}) :
    IsIso (SimplicialPresheaf.mappingSpacePrecomp f Z) := by
  refine ⟨⟨SimplicialPresheaf.mappingSpacePrecomp (inv f) Z, ?_, ?_⟩⟩ <;>
    erw [← eHomWhiskerRight_comp] <;> simp <;> rfl

/-- Degenerate case of the Segal transfer: every isomorphism of internal categories in
`SSet.{0}` is both a weak equivalence and a fibration of `segalModelStructure`. Its nerve is an
isomorphism of simplicial spaces, which is a Segal-local weak equivalence (mapping spaces into
every local object change by an isomorphism) and lifts against everything.
Catalogue: qt-con-transferred-model-structure-on-internal-categories. -/
theorem segalModelStructure_of_isIso {X Y : InternalCategory SSet.{0}} (f : X ⟶ Y) [IsIso f] :
    segalModelStructure.weakEquivalences f ∧ segalModelStructure.fibrations f :=
  ⟨fun Z _ =>
    have := isIso_mappingSpacePrecomp (nerveFunctor.map f) Z
    weakEquivalences_of_isIso _,
    MorphismProperty.rlp_of_isIso _ _⟩

open SSet.modelCategoryQuillen in
/-- The discrete internal category on a simplicial set `S` is strongly Segal iff `S` is a Kan
complex: its source and target are identities, which are always fibrations.
Catalogue: qt-def-strongly-segal-internal-category. -/
theorem isStronglySegal_discrete_iff (S : SSet.{u}) :
    (discrete S).IsStronglySegal ↔ SSet.KanComplex S :=
  have h : Fibration (𝟙 S) := (fibration_iff _).2 (MorphismProperty.id_mem _ _)
  ⟨fun hS => hS.1, fun hS => ⟨hS, hS, h, h⟩⟩

/-- The discrete internal category on `Δ[1]` is not strongly Segal, though its source and target
are fibrations: `Δ[1]` is not a Kan complex.
Catalogue: qt-def-strongly-segal-internal-category. -/
theorem not_isStronglySegal_discrete_stdSimplex_one :
    ¬ (discrete (Δ[1] : SSet.{u})).IsStronglySegal :=
  fun h => HigherCat.not_kanComplex_stdSimplex_one ((isStronglySegal_discrete_iff _).1 h)

/-- The codiscrete internal category on a simplicial set `S`: `obj = S`,
`mor = S ⨯ S`, source and target the projections, exactly one morphism between any two
objects. -/
noncomputable def codiscrete (S : SSet.{u}) : InternalCategory SSet.{u} where
  obj := S
  mor := S ⨯ S
  src := prod.fst
  tgt := prod.snd
  ident := prod.lift (𝟙 S) (𝟙 S)
  comp := prod.lift (pullback.fst _ _ ≫ prod.fst) (pullback.snd _ _ ≫ prod.snd)
  ident_src := prod.lift_fst _ _
  ident_tgt := prod.lift_snd _ _
  comp_src := prod.lift_fst _ _
  comp_tgt := prod.lift_snd _ _
  id_comp := by
    apply prod.hom_ext
    · simp [prod.lift_fst, pullback.lift_fst_assoc, pullback.lift_snd_assoc]
    · simp [prod.lift_fst, pullback.lift_fst_assoc, pullback.lift_snd_assoc]
  comp_id := by
    apply prod.hom_ext
    · simp [prod.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc]
    · simp [prod.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc]
  assoc := by
    apply prod.hom_ext
    · simp [prod.lift_fst, prod.lift_snd, pullback.lift_fst_assoc,
      pullback.lift_snd_assoc]
    · simp [prod.lift_fst, prod.lift_snd, pullback.lift_fst_assoc,
      pullback.lift_snd_assoc]

open SSet.modelCategoryQuillen in
/-- The codiscrete internal category on a simplicial set `S` is strongly Segal iff `S` is a Kan
complex: the projections `S ⨯ S → S` are base changes of `S → *`.
Catalogue: qt-def-strongly-segal-internal-category. -/
theorem isStronglySegal_codiscrete_iff (S : SSet.{u}) :
    (codiscrete S).IsStronglySegal ↔ SSet.KanComplex S := by
  have hpb := IsPullback.of_hasBinaryProduct' S S
  have e {X Y : SSet.{u}} (f : X ⟶ Y) := SSet.modelCategoryQuillen.fibration_iff f
  refine ⟨fun h => h.1, fun (h : Fibration (terminal.from S)) => ?_⟩
  have h' := (e _).1 h
  have h₁ : Fibration (prod.fst : S ⨯ S ⟶ S) :=
    (e _).2 (MorphismProperty.of_isPullback hpb.flip h')
  have h₂ : Fibration (prod.snd : S ⨯ S ⟶ S) :=
    (e _).2 (MorphismProperty.of_isPullback hpb h')
  have h₃ : Fibration (prod.fst ≫ terminal.from S : S ⨯ S ⟶ ⊤_ SSet.{u}) := inferInstance
  exact ⟨h, by rwa [terminal.comp_from] at h₃, h₁, h₂⟩

/-- A one-point ⸢interval⸣ `(a, a)` is not an object of `Int^c`.
Catalogue: qt-con-int-c-the-internal-category-of-closed-intervals-in-r. -/
theorem closedIntervals_obj_ne_point (a : ℝ) (p : closedIntervals.obj) :
    (p : closedIntervalsObj).1 ≠ (a, a) := fun h => by
  have hp := (p : closedIntervalsObj).2
  rw [h] at hp
  exact lt_irrefl a hp

/-- `[0, 1] ≤ [1, 2]` is a morphism of `Int^c`, with source `[0, 1]` and target `[1, 2]`.
Catalogue: qt-con-int-c-the-internal-category-of-closed-intervals-in-r. -/
theorem closedIntervals_exists_mor :
    ∃ q : closedIntervals.mor, (closedIntervals.src q : closedIntervalsObj).1 = (0, 1) ∧
      (closedIntervals.tgt q : closedIntervalsObj).1 = (1, 2) :=
  ⟨(⟨⟨⟨(0, 1), by norm_num⟩, ⟨(1, 2), by norm_num⟩⟩, by norm_num, by norm_num⟩ :
    closedIntervalsMor), rfl, rfl⟩

/-- There is no morphism `[0, 3] → [1, 2]` (right endpoint decreases) nor `[1, 2] → [0, 3]`
(left endpoint decreases) in `Int^c`.
Catalogue: qt-con-int-c-the-internal-category-of-closed-intervals-in-r. -/
theorem closedIntervals_no_mor (q : closedIntervalsMor) :
    ¬ ((q.1.1 : ℝ × ℝ) = (0, 3) ∧ (q.1.2 : ℝ × ℝ) = (1, 2)) ∧
      ¬ ((q.1.1 : ℝ × ℝ) = (1, 2) ∧ (q.1.2 : ℝ × ℝ) = (0, 3)) := by
  obtain ⟨h₁, h₂⟩ := q.2
  constructor <;> rintro ⟨e₁, e₂⟩ <;> simp only [Prod.ext_iff] at e₁ e₂ <;>
    linarith [e₁.1, e₁.2, e₂.1, e₂.2]

/-- Translation `[a, b] ↦ [a + 1, b + 1]` of a closed interval. -/
def shiftInterval (x : {p : ℝ × ℝ // p.1 < p.2}) : {p : ℝ × ℝ // p.1 < p.2} :=
  ⟨(x.1.1 + 1, x.1.2 + 1), add_lt_add_left x.2 1⟩

/-- Translation of closed intervals is continuous. -/
lemma continuous_shiftInterval : Continuous shiftInterval := by
  unfold shiftInterval; fun_prop

/-- Translation by `1` on the object space of `Int^c`. -/
noncomputable def shiftObj : @Quiver.Hom TopCat.{0} CategoryStruct.toQuiver closedIntervals.obj
    closedIntervals.obj := show closedIntervalsObj ⟶ closedIntervalsObj from
  TopCat.ofHom ⟨shiftInterval, continuous_shiftInterval⟩

/-- Translation by `1` on the morphism space of `Int^c`:
`I₀ ≤ I₁ ↦ I₀ + 1 ≤ I₁ + 1`. -/
noncomputable def shiftMor : @Quiver.Hom TopCat.{0} CategoryStruct.toQuiver closedIntervals.mor
    closedIntervals.mor := show closedIntervalsMor ⟶ closedIntervalsMor from
  TopCat.ofHom ⟨fun q => ⟨(shiftInterval q.1.1, shiftInterval q.1.2),
    add_le_add_left q.2.1 1, add_le_add_left q.2.2 1⟩, by
      have := continuous_shiftInterval; fun_prop⟩

/-- Maps into `Int^c_1` are determined by their source and target. -/
lemma closedIntervalsMor_hom_ext {W : TopCat.{0}} {f g : W ⟶ closedIntervals.mor}
    (h₁ : f ≫ closedIntervals.src = g ≫ closedIntervals.src)
    (h₂ : f ≫ closedIntervals.tgt = g ≫ closedIntervals.tgt) : f = g :=
  TopCat.ext fun z => Subtype.ext (Prod.ext (ConcreteCategory.congr_hom h₁ z)
    (ConcreteCategory.congr_hom h₂ z))

/-- The inhabitant: translation by `1` is an internal functor `Int^c ⟶ Int^c`, sending
`[a, b]` to `[a + 1, b + 1]` and `I₀ ≤ I₁` to `I₀ + 1 ≤ I₁ + 1`.
Catalogue: qt-con-nerve-functor-from-internal-categories-to-simplicial-spaces. -/
noncomputable def closedIntervalsShift : Hom closedIntervals closedIntervals :=
  have hs : (shiftMor : closedIntervals.mor ⟶ closedIntervals.mor) ≫ closedIntervals.src =
      closedIntervals.src ≫ (shiftObj : closedIntervals.obj ⟶ closedIntervals.obj) :=
    TopCat.ext fun _ => rfl
  have ht : (shiftMor : closedIntervals.mor ⟶ closedIntervals.mor) ≫ closedIntervals.tgt =
      closedIntervals.tgt ≫ (shiftObj : closedIntervals.obj ⟶ closedIntervals.obj) :=
    TopCat.ext fun _ => rfl
  { obj := shiftObj
    mor := shiftMor
    src_comm := hs
    tgt_comm := ht
    ident_comm := TopCat.ext fun _ => rfl
    comp_comm := closedIntervalsMor_hom_ext
      (by simp only [Category.assoc, hs, reassoc_of% closedIntervals.comp_src,
            closedIntervals.comp_src, pullback.map, pullback.lift_fst_assoc])
      (by simp only [Category.assoc, ht, reassoc_of% closedIntervals.comp_tgt,
            closedIntervals.comp_tgt, pullback.map, pullback.lift_snd_assoc]) }

/-- The translation functor moves the interval `[0, 1]` to `[1, 2]`, so it is not the identity.
Catalogue: qt-con-nerve-functor-from-internal-categories-to-simplicial-spaces. -/
theorem closedIntervalsShift_ne_id :
    (closedIntervalsShift : closedIntervals ⟶ closedIntervals) ≠ 𝟙 closedIntervals := by
  intro h
  have h' : (shiftObj : closedIntervalsObj ⟶ closedIntervalsObj) = 𝟙 closedIntervalsObj :=
    congrArg Hom.obj h
  have := congrArg (fun x : closedIntervalsObj => x.1.1)
    (ConcreteCategory.congr_hom h' ⟨(0, 1), by norm_num⟩)
  change (0 : ℝ) + 1 = 0 at this
  norm_num at this

/-- Test object: the interval `[0, 1]` as a point of `Int^c_0`. -/
def interval01 : closedIntervalsObj := ⟨(0, 1), by norm_num⟩

/-- Test object: the interval `[1, 2]` as a point of `Int^c_0`. -/
def interval12 : closedIntervalsObj := ⟨(1, 2), by norm_num⟩

/-- Test object: the constant map from the one-point space to `Int^c_0` at an interval. -/
def constInterval (I : closedIntervalsObj) : TopCat.of Unit ⟶ closedIntervalsObj :=
  TopCat.ofHom (ContinuousMap.const _ I)

/-- Test object: the point `[0, 1]` of `Int^c` over the one-point space. -/
noncomputable def point01 : Points closedIntervals (TopCat.of Unit) :=
  Points.mk (constInterval interval01)

/-- Test object: the point `[1, 2]` of `Int^c` over the one-point space. -/
noncomputable def point12 : Points closedIntervals (TopCat.of Unit) :=
  Points.mk (constInterval interval12)

/-- Test object: the constant simplicial set on `Bool` (two vertices). -/
def boolSSet : SSet.{0} := (Functor.const _).obj Bool

/-- Test object: the constant simplicial set on `Unit` (one vertex). -/
def unitSSet : SSet.{0} := (Functor.const _).obj Unit

/-- `Points.mk` sends the two constant maps at `[0, 1]` and `[1, 2]` to different points of
`Int^c`. The correct value of `Points.mk` is the identity on `T ⟶ obj`, which is itself the
identity junk value; this excludes a constant value only.
Catalogue: qt-con-nerve-functor-from-internal-categories-to-simplicial-spaces. -/
theorem points_mk_closedIntervals_ne :
    Points.mk (X := closedIntervals) (constInterval interval01) ≠
      Points.mk (X := closedIntervals) (constInterval interval12) := by
  intro h
  have := congrArg (fun x : Points closedIntervals (TopCat.of Unit) =>
    ((Points.hom x : TopCat.of Unit ⟶ closedIntervalsObj) Unit.unit).1.1) h
  change (0 : ℝ) = 1 at this
  norm_num at this

/-- The point `[0, 1]` over the one-point space has underlying interval `(0, 1)` under
`Points.hom`. The correct value of `Points.hom` is the identity on `T ⟶ obj`, which is itself the
identity junk value; this excludes a constant value only.
Catalogue: qt-con-nerve-functor-from-internal-categories-to-simplicial-spaces. -/
theorem points_hom_point01 :
    ((Points.hom point01 : TopCat.of Unit ⟶ closedIntervalsObj) Unit.unit).1 = (0, 1) := rfl

/-- The points of `Int^c` over the one-point space form a nontrivial type: `[0, 1]` and `[1, 2]`
are distinct points, so `Points` is neither empty nor a one-point type.
Catalogue: qt-con-nerve-functor-from-internal-categories-to-simplicial-spaces. -/
theorem points_closedIntervals_nontrivial :
    Nontrivial (Points closedIntervals (TopCat.of Unit)) :=
  ⟨⟨point01, point12, points_mk_closedIntervals_ne⟩⟩

/-- Restricting the identity point of `Int^c_0` along translation by `1` gives translation by
`1`: it sends `[0, 1]` to `[1, 2]`, where the identity functor would give `[0, 1]`.
Catalogue: qt-con-nerve-functor-from-internal-categories-to-simplicial-spaces. -/
theorem points_precomp_shiftObj :
    ((Points.hom ((Points.precomp closedIntervals shiftObj).obj (Points.mk (𝟙 _))) :
      closedIntervalsObj ⟶ closedIntervalsObj) interval01).1 = (1, 2) := by
  change ((0 : ℝ) + 1, (1 : ℝ) + 1) = (1, 2)
  norm_num

/-- The translation functor of `Int^c` acts on points by translation: it sends the identity
point to translation by `1`, moving `[0, 1]` to `[1, 2]` (the identity functor would fix it).
Catalogue: qt-con-nerve-functor-from-internal-categories-to-simplicial-spaces. -/
theorem hom_pointsMap_closedIntervalsShift :
    ((Points.hom ((Hom.pointsMap (closedIntervalsShift : closedIntervals ⟶ closedIntervals)
      closedIntervals.obj).obj (Points.mk (𝟙 _))) : closedIntervalsObj ⟶ closedIntervalsObj)
        interval01).1 = (1, 2) := by
  change ((0 : ℝ) + 1, (1 : ℝ) + 1) = (1, 2)
  norm_num

/-- The category of `toPresheafCat` of `Int^c` at the one-point space has at least two objects
(`[0, 1]` and `[1, 2]`): it is neither the empty nor the terminal category.
Catalogue: qt-con-nerve-functor-from-internal-categories-to-simplicial-spaces. -/
theorem toPresheafCat_closedIntervals_nontrivial :
    Nontrivial ((toPresheafCat.obj closedIntervals).obj (op (TopCat.of Unit))) :=
  points_closedIntervals_nontrivial

/-- Level `0` of `toSimplicialCat` of the discrete internal category on the two-vertex constant
simplicial set has two distinct objects (its two vertices): it is neither empty nor terminal.
Catalogue: qt-con-nerve-functor-from-internal-categories-to-simplicial-spaces. -/
theorem toSimplicialCat_discrete_bool_nontrivial :
    Nontrivial ((toSimplicialCat.obj (discrete boolSSet)).obj (op ⦋0⦌)) :=
  ⟨⟨Points.mk ((SSet.yonedaEquiv (X := (discrete boolSSet).obj) (n := ⦋0⦌)).symm true),
    Points.mk ((SSet.yonedaEquiv (X := (discrete boolSSet).obj) (n := ⦋0⦌)).symm false),
    fun h => Bool.noConfusion
      ((SSet.yonedaEquiv (X := (discrete boolSSet).obj) (n := ⦋0⦌)).symm.injective h)⟩⟩

/-- The degeneracy of `Int^c` sends `[0, 1]` to `[0, 1] ≤ [0, 1]` and `[1, 2]` to
`[1, 2] ≤ [1, 2]`: a value pinned at two points, which no constant map has.
Catalogue: qt-con-int-c-the-internal-category-of-closed-intervals-in-r. -/
theorem closedIntervalsIdent_apply :
    (closedIntervalsIdent interval01).1 = (interval01, interval01) ∧
      (closedIntervalsIdent interval12).1 = (interval12, interval12) :=
  ⟨rfl, rfl⟩

/-- Test object: the morphism `[0, 1] ≤ [1, 2]` of `Int^c` over the one-point space. -/
def morLow : TopCat.of Unit ⟶ closedIntervalsMor :=
  TopCat.ofHom (ContinuousMap.const _
    ⟨(⟨(0, 1), by norm_num⟩, ⟨(1, 2), by norm_num⟩), by norm_num, by norm_num⟩)

/-- Test object: the morphism `[1, 2] ≤ [2, 3]` of `Int^c` over the one-point space. -/
def morHigh : TopCat.of Unit ⟶ closedIntervalsMor :=
  TopCat.ofHom (ContinuousMap.const _
    ⟨(⟨(1, 2), by norm_num⟩, ⟨(2, 3), by norm_num⟩), by norm_num, by norm_num⟩)

/-- `morLow` and `morHigh` are composable: the target of the first is the source of the second. -/
lemma morLow_tgt_eq_morHigh_src : morLow ≫ closedIntervalsTgt = morHigh ≫ closedIntervalsSrc :=
  TopCat.ext fun _ => rfl

/-- Composition of `Int^c` sends the composable pair `([0, 1] ≤ [1, 2], [1, 2] ≤ [2, 3])` to
`[0, 1] ≤ [2, 3]`, with endpoints `(0, 1)` and `(2, 3)`.
Catalogue: qt-con-int-c-the-internal-category-of-closed-intervals-in-r. -/
theorem closedIntervalsComp_apply :
    ((closedIntervalsComp (pullback.lift morLow morHigh morLow_tgt_eq_morHigh_src Unit.unit)).1.1.1
      = (0, 1)) ∧
    ((closedIntervalsComp (pullback.lift morLow morHigh morLow_tgt_eq_morHigh_src Unit.unit)).1.2.1
      = (2, 3)) := by
  have h₁ := ConcreteCategory.congr_hom
    (pullback.lift_fst morLow morHigh morLow_tgt_eq_morHigh_src) Unit.unit
  have h₂ := ConcreteCategory.congr_hom
    (pullback.lift_snd morLow morHigh morLow_tgt_eq_morHigh_src) Unit.unit
  rw [ConcreteCategory.comp_apply] at h₁ h₂
  constructor
  · change ((pullback.fst closedIntervalsTgt closedIntervalsSrc
      (pullback.lift morLow morHigh morLow_tgt_eq_morHigh_src Unit.unit)).1.1 : ℝ × ℝ) = _
    rw [h₁]; rfl
  · change ((pullback.snd closedIntervalsTgt closedIntervalsSrc
      (pullback.lift morLow morHigh morLow_tgt_eq_morHigh_src Unit.unit)).1.2 : ℝ × ℝ) = _
    rw [h₂]; rfl

/-- `ICat_Se` has two distinct objects: the discrete internal categories on the two-vertex and
on the one-vertex constant simplicial sets, so it is neither empty nor a one-point type.
Catalogue: qt-def-strongly-segal-internal-category. -/
theorem stronglySegalInternalCategory_nontrivial : Nontrivial StronglySegalInternalCategory.{0} :=
  ⟨⟨⟨discrete boolSSet, (isStronglySegal_discrete_iff _).2 (SSet.kanComplex_const _)⟩,
    ⟨discrete unitSSet, (isStronglySegal_discrete_iff _).2 (SSet.kanComplex_const _)⟩, fun h => by
      have e : Bool = Unit :=
        congrArg (fun X : StronglySegalInternalCategory.{0} => X.obj.obj.obj (op ⦋0⦌)) h
      exact Bool.noConfusion
        ((cast_inj e).1 (Subsingleton.elim (cast e true) (cast e false)))⟩⟩

end CategoryTheory.InternalCategory.Sanity
