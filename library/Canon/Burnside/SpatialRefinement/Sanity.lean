import Canon.Burnside.SpatialRefinement
import Canon.Lemmas.Bicategory.PosetLax
import Canon.Lemmas.BoxMap.Continuity
import Canon.Lemmas.BoxMap.Induced
import Canon.Lemmas.Burnside.ChainBoxes
import Canon.Lemmas.Burnside.CoherentExists

/-!
# Tests for spatial refinements

The maps of a refinement on the base points and on the boxes of the elements of a
correspondence, for one morphism and for a sequence of morphisms at every value of the
parameters; the spheres that these maps reach and their degrees, which are the numbers of
elements of the correspondence; the path of box maps from the composite of two maps to the
map of the composite; refinements with prescribed box maps on the morphisms; the obstruction
to refinements of dimension zero; a diagram that has a refinement of dimension one and none of
dimension zero, and the degree of its refinements; a refinement on the chain `0 < 1 < 2` that
does not commute; composites and relabellings of collections of little boxes; the collection
of a sequence of two morphisms at the parameters `0` and `1`; the collection of the empty
sequence, which is made of whole cubes, and the collection and the map of an identity; an
identity between two morphisms changes nothing; the collections, and so the diagram, are
determined by the collections of the sequences of non-identity morphisms; the order of the
little intervals in dimension one, which the structure 2-morphisms of the diagram keep;
refinements of every dimension on the chain `0 < 1 < 2` with prescribed collections of little
boxes.
-/

namespace Burnside

namespace SpatialRefinementSanity

open CategoryTheory

universe v₁ u₁ u

variable {C : Type u₁} [Category.{v₁} C]
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u}} {k : ℕ}

/-- Property. The maps of a spatial refinement preserve the base points of the wedges. -/
theorem map_base (R : SpatialRefinement F k) {x y : C} (p : Quiver.Path x y)
    (t : Fin (p.length - 1) → unitInterval) :
    R.diagram.map p (t, BoxMap.Wedge.base) = BoxMap.Wedge.base :=
  R.diagram.map_base p t

/-- Property. The map of a morphism `f` sends the sphere of the source of an element of the
correspondence `F f` onto the sphere of its target. -/
theorem exists_map_eq_mk (R : SpatialRefinement F k) {x y : C} (f : x ⟶ y)
    (a : (F.map f.toLoc).carrier) (p : Fin k → unitInterval) :
    ∃ q : Fin k → unitInterval,
      R.diagram.map f.toPath (fun _ => 0, BoxMap.Wedge.mk ((F.map f.toLoc).source a) q) =
        BoxMap.Wedge.mk ((F.map f.toLoc).target a) p := by
  have key : ∀ g : x ⟶ y, g = f →
      (∃ e : BoxMap.Config k (F.map g.toLoc).source, ∀ z, R.diagram.map f.toPath (fun _ => 0, z) =
        BoxMap.induced (F.map g.toLoc).source (F.map g.toLoc).target e z) →
      ∃ q : Fin k → unitInterval,
        R.diagram.map f.toPath (fun _ => 0, BoxMap.Wedge.mk ((F.map f.toLoc).source a) q) =
          BoxMap.Wedge.mk ((F.map f.toLoc).target a) p := by
    rintro g rfl ⟨e, he⟩
    obtain ⟨q, hq⟩ := BoxMap.exists_induced_eq_mk _ (F.map g.toLoc).target e a p
    exact ⟨q, (he _).trans hq⟩
  obtain ⟨e, he⟩ := R.refines f.toPath
  exact key (composePath f.toPath) (composePath_toPath f) ⟨e fun _ => 0, fun z => he _ z⟩

/-- The correspondence that the diagram `F` gives to the composite of a sequence `p` of
composable morphisms. -/
abbrev ofPath (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u}) {x y : C}
    (p : Quiver.Path x y) : F.obj ⟨x⟩ ⟶ F.obj ⟨y⟩ :=
  F.map (composePath p).toLoc

/-- Property. More generally, for every sequence `p` of composable morphisms and every value
`t` of the parameters, the map of `p` at `t` sends the sphere of the source of an element of
the correspondence of the composite of `p` onto the sphere of its target. -/
theorem exists_map_path_eq_mk (R : SpatialRefinement F k) {x y : C} (p : Quiver.Path x y)
    (t : Fin (p.length - 1) → unitInterval) (a : (ofPath F p).carrier)
    (q₀ : Fin k → unitInterval) :
    ∃ q : Fin k → unitInterval,
      R.diagram.map p (t, BoxMap.Wedge.mk ((ofPath F p).source a) q) =
        BoxMap.Wedge.mk ((ofPath F p).target a) q₀ := by
  obtain ⟨e, he⟩ := R.refines p
  obtain ⟨q, hq⟩ := BoxMap.exists_induced_eq_mk _ (ofPath F p).target (e t) a q₀
  exact ⟨q, (he t _).trans hq⟩

/-- Property. The maps of a refinement reach only the spheres that the correspondences reach:
if the map of a sequence `p`, at some value of the parameters, sends a point of the sphere of
`u` to a point of the sphere of `v` other than the base point, then some element of the
correspondence of the composite of `p` has source `u` and target `v`. -/
theorem exists_source_target_of_map_eq_mk (R : SpatialRefinement F k) {x y : C}
    (p : Quiver.Path x y) (t : Fin (p.length - 1) → unitInterval) (u : (F.obj ⟨x⟩).carrier)
    (v : (F.obj ⟨y⟩).carrier) (q q' : Fin k → unitInterval)
    (h : R.diagram.map p (t, BoxMap.Wedge.mk u q) = BoxMap.Wedge.mk v q')
    (hq' : BoxMap.Wedge.mk v q' ≠ (BoxMap.Wedge.base : BoxMap.Wedge (F.obj ⟨y⟩).carrier k)) :
    ∃ a : (ofPath F p).carrier, (ofPath F p).source a = u ∧ (ofPath F p).target a = v := by
  obtain ⟨e, he⟩ := R.refines p
  rw [he] at h
  by_cases hex : ∃ a, (ofPath F p).source a = u ∧
      ∀ j, (e t).lower a j < q j ∧ (q j : ℝ) < (e t).upper a j
  · obtain ⟨a, rfl, ha⟩ := hex
    rw [BoxMap.induced_mk_of_mem _ _ (e t) a q ha] at h
    rcases (BoxMap.Wedge.mk_eq_mk_iff _ _ _ _).1 h with ⟨hv, -⟩ | ⟨-, hb⟩
    · exact ⟨a, rfl, hv⟩
    · exact absurd (BoxMap.Wedge.mk_eq_base v hb) hq'
  · rw [BoxMap.induced_mk_of_forall_not _ _ (e t) u q fun a ha hq => hex ⟨a, ha, hq⟩] at h
    exact absurd h.symm hq'

/-- The map of one morphism in a spatial refinement. -/
def mapOf (R : SpatialRefinement F k) {x y : C} (f : x ⟶ y) :
    BoxMap.Wedge (F.obj ⟨x⟩).carrier k → BoxMap.Wedge (F.obj ⟨y⟩).carrier k :=
  fun a => R.diagram.map f.toPath (fun _ => 0, a)

/-- Property. For two composable morphisms `f` and `g`, the composite of the maps of `f` and
of `g` is joined to the map of `f ≫ g` by a path of disjoint box maps that refine the
correspondence of the composite: a continuous path of collections of little boxes whose box
map is the composite of the two maps at `0` and the map of the composite at `1`. -/
theorem exists_path_config (R : SpatialRefinement F k) {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    ∃ e : C(unitInterval, BoxMap.Config k (ofPath F (f.toPath.comp g.toPath)).source),
      BoxMap.induced (ofPath F (f.toPath.comp g.toPath)).source
          (ofPath F (f.toPath.comp g.toPath)).target (e 0) = mapOf R g ∘ mapOf R f ∧
      BoxMap.induced (ofPath F (f.toPath.comp g.toPath)).source
          (ofPath F (f.toPath.comp g.toPath)).target (e 1) = mapOf R (f ≫ g) := by
  obtain ⟨e, he⟩ := R.refines (f.toPath.comp g.toPath)
  refine ⟨e.comp ⟨fun s _ => s, continuous_pi fun _ => continuous_id⟩, funext fun a => ?_,
    funext fun a => ?_⟩
  · exact (he (fun _ => 0) a).symm.trans (R.diagram.map_zero f.toPath g.toPath (fun _ => 0) a rfl)
  · have h := R.diagram.map_one Quiver.Path.nil f g Quiver.Path.nil (fun _ => 1) a rfl
    have hl : R.diagram.map (f.toPath.comp g.toPath) (fun _ => 1, a) =
        R.diagram.map ((Quiver.Path.nil.cons f).comp (g.toPath.comp Quiver.Path.nil))
          (fun _ : Fin (((Quiver.Path.nil.cons f).comp (g.toPath.comp Quiver.Path.nil)).length - 1)
            => (1 : unitInterval), a) := rfl
    refine (he (fun _ => 1) a).symm.trans (hl.trans (h.trans ?_))
    change R.diagram.map (f ≫ g).toPath _ = R.diagram.map (f ≫ g).toPath _
    congr 2
    funext j
    exact j.elim0

/-- Property (the first step of the proof of Proposition 5.22). Let the sequences of composable
non-identity morphisms of `C` have length at most `m`, with `1 ≤ m ≤ k`. For any choice of a
collection of `k`-dimensional little boxes for every non-identity morphism there is a
`k`-dimensional spatial refinement whose maps on these morphisms are the disjoint box maps of
the chosen collections. -/
theorem exists_mapOf_eq_induced {m : ℕ} (hC : ChainLengthLE C m) (hm : 1 ≤ m) (hk : m ≤ k)
    (e : ∀ ⦃x y : C⦄ (f : x ⟶ y), (∀ h, f ≠ eqToHom h) →
      BoxMap.Config k (ofPath F f.toPath).source) :
    ∃ R : SpatialRefinement F k, ∀ ⦃x y : C⦄ (f : x ⟶ y) (hf : ∀ h, f ≠ eqToHom h),
      mapOf R f = BoxMap.induced (ofPath F f.toPath).source (ofPath F f.toPath).target
        (e f hf) := by
  let e' : ∀ ⦃x y : C⦄ (p : Quiver.Path x y), IsChain 1 p →
      BoxMap.Config k (F.map (composePath p).toLoc).source := fun x y p =>
    match y, p with
    | _, .nil => fun hp => absurd hp.2.1 (lt_irrefl 0)
    | _, .cons .nil f => fun hp => e f ((noIdentity_toPath f).1 hp.1)
    | _, .cons (.cons _ _) _ => fun hp => absurd hp.2.2 (by simp [Quiver.Path.length_cons])
  obtain ⟨R, hR⟩ := exists_spatialRefinement_of_config hC hm hk e'
  exact ⟨R, fun x y f hf => funext fun a =>
    hR f.toPath ⟨(noIdentity_toPath f).2 hf, Nat.one_pos, le_rfl⟩ _ a⟩

/-- The points of the sphere of `u` that a disjoint box map sends to a given point of the
sphere of `v`, other than the base point, are as many as the labels with source `u` and target
`v`: there is exactly one such point in the box of every such label, and none elsewhere. -/
theorem card_induced_fibre {A X Y : Type*} [Finite A] (s : A → X) (t : A → Y) (e : BoxMap.Config k s)
    (u : X) (v : Y) (q₀ : Fin k → unitInterval)
    (hq₀ : BoxMap.Wedge.mk v q₀ ≠ (BoxMap.Wedge.base : BoxMap.Wedge Y k)) :
    Nat.card {q : Fin k → unitInterval //
        BoxMap.induced s t e (BoxMap.Wedge.mk u q) = BoxMap.Wedge.mk v q₀} =
      Nat.card {a : A // s a = u ∧ t a = v} := by
  have key : ∀ q : {q : Fin k → unitInterval //
        BoxMap.induced s t e (BoxMap.Wedge.mk u q) = BoxMap.Wedge.mk v q₀},
      ∃ a : {a : A // s a = u ∧ t a = v},
        (∀ j, e.lower a.1 j < q.1 j ∧ (q.1 j : ℝ) < e.upper a.1 j) ∧
          BoxMap.rescale (e.lower a.1, e.upper a.1) q.1 = q₀ := by
    rintro ⟨q, hq⟩
    by_cases hex : ∃ a, s a = u ∧ ∀ j, e.lower a j < q j ∧ (q j : ℝ) < e.upper a j
    · obtain ⟨a, rfl, ha⟩ := hex
      rw [BoxMap.induced_mk_of_mem s t e a q ha] at hq
      rcases (BoxMap.Wedge.mk_eq_mk_iff _ _ _ _).1 hq with ⟨hv, hr⟩ | ⟨-, hb⟩
      · exact ⟨⟨a, rfl, hv⟩, ha, hr⟩
      · exact absurd (BoxMap.Wedge.mk_eq_base v hb) hq₀
    · rw [BoxMap.induced_mk_of_forall_not s t e u q fun a ha hq => hex ⟨a, ha, hq⟩] at hq
      exact absurd hq.symm hq₀
  choose g hg using key
  refine Nat.card_eq_of_bijective g ⟨fun q q' h => ?_, fun a => ?_⟩
  · have h₁ := hg q
    have h₂ := hg q'
    rw [← h] at h₂
    refine Subtype.ext (funext fun j => Subtype.ext ?_)
    have hw := sub_pos.2 (e.lower_lt_upper (g q).1 j)
    have e₁ := BoxMap.coe_rescale_of_mem (e.lower (g q).1, e.upper (g q).1) q.1 j
      (e.lower_lt_upper (g q).1 j) (h₁.1 j).1.le (h₁.1 j).2.le
    have e₂ := BoxMap.coe_rescale_of_mem (e.lower (g q).1, e.upper (g q).1) q'.1 j
      (e.lower_lt_upper (g q).1 j) (h₂.1 j).1.le (h₂.1 j).2.le
    rw [h₁.2] at e₁
    rw [h₂.2, e₁] at e₂
    have e₃ := (div_left_inj' hw.ne').1 e₂
    linarith
  · obtain ⟨a, rfl, rfl⟩ := a
    have hsub := (Set.Icc_subset_Icc_iff (fun i => (e.lower_lt_upper a i).le)).1 (e.subset_unit a)
    have hq₀' : ∀ j, (0 : ℝ) < q₀ j ∧ (q₀ j : ℝ) < 1 := fun j => by
      have hne : ¬ ∃ j, q₀ j = 0 ∨ q₀ j = 1 := fun hb => hq₀ (BoxMap.Wedge.mk_eq_base _ hb)
      refine ⟨lt_of_le_of_ne (q₀ j).2.1 fun h0 => hne ⟨j, Or.inl (Subtype.ext h0.symm)⟩,
        lt_of_le_of_ne (q₀ j).2.2 fun h1 => hne ⟨j, Or.inr (Subtype.ext h1)⟩⟩
    have hq : ∀ j, e.lower a j < e.lower a j + q₀ j * (e.upper a j - e.lower a j) ∧
        e.lower a j + q₀ j * (e.upper a j - e.lower a j) < e.upper a j := fun j => by
      have hw := sub_pos.2 (e.lower_lt_upper a j)
      have h0 := mul_pos (hq₀' j).1 hw
      have h1 := mul_lt_mul_of_pos_right (hq₀' j).2 hw
      constructor <;> linarith
    have hval : BoxMap.induced s t e (BoxMap.Wedge.mk (s a) fun j =>
        ⟨e.lower a j + q₀ j * (e.upper a j - e.lower a j),
          (hsub.1 j).trans (hq j).1.le, (hq j).2.le.trans (hsub.2 j)⟩) =
          BoxMap.Wedge.mk (t a) q₀ := by
      rw [BoxMap.induced_mk_of_mem s t e a _ hq]
      refine congrArg (BoxMap.Wedge.mk (t a)) (funext fun j => Subtype.ext ?_)
      rw [BoxMap.coe_rescale_of_mem _ _ j (e.lower_lt_upper a j) (hq j).1.le (hq j).2.le]
      have hw := (sub_pos.2 (e.lower_lt_upper a j)).ne'
      change (e.lower a j + q₀ j * (e.upper a j - e.lower a j) - e.lower a j) /
        (e.upper a j - e.lower a j) = q₀ j
      field_simp
      ring
    refine ⟨⟨_, hval⟩, Subtype.ext ?_⟩
    have h₁ := hg ⟨_, hval⟩
    exact BoxMap.Config.eq_of_mem_Icc s e ((g ⟨_, hval⟩).2.1.trans rfl)
      (p := fun j => e.lower a j + q₀ j * (e.upper a j - e.lower a j))
      ⟨fun j => (h₁.1 j).1.le, fun j => (h₁.1 j).2.le⟩ ⟨fun j => (hq j).1.le, fun j => (hq j).2.le⟩

/-- Value. A refinement has the matrix of the diagram as its degrees: for a sequence `p` of
composable morphisms and a value `t` of the parameters, the points of the sphere of `u` that
the map of `p` at `t` sends to a given point of the sphere of `v`, other than the base point,
are as many as the elements of the correspondence of the composite of `p` with source `u` and
target `v`. -/
theorem card_map_fibre (R : SpatialRefinement F k) {x y : C} (p : Quiver.Path x y)
    (t : Fin (p.length - 1) → unitInterval) (u : (F.obj ⟨x⟩).carrier) (v : (F.obj ⟨y⟩).carrier)
    (q₀ : Fin k → unitInterval)
    (hq₀ : BoxMap.Wedge.mk v q₀ ≠ (BoxMap.Wedge.base : BoxMap.Wedge (F.obj ⟨y⟩).carrier k)) :
    Nat.card {q : Fin k → unitInterval //
        R.diagram.map p (t, BoxMap.Wedge.mk u q) = BoxMap.Wedge.mk v q₀} =
      Nat.card {a : (ofPath F p).carrier //
        (ofPath F p).source a = u ∧ (ofPath F p).target a = v} := by
  obtain ⟨e, he⟩ := R.refines p
  rw [← card_induced_fibre _ _ (e t) u v q₀ hq₀]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun q => by rw [he])

/-- Property. A diagram with a spatial refinement of dimension zero sends every morphism to a
correspondence with an injective source map: two disjoint boxes do not fit in a point. -/
theorem source_injective_of_zero (R : SpatialRefinement F 0) {x y : C} (f : x ⟶ y) :
    Function.Injective (F.map f.toLoc).source := by
  obtain ⟨e, -⟩ := R.refines f.toPath
  have h := BoxMap.Config.injective_of_zero (e fun _ => 0)
  rwa [composePath_toPath] at h

/-- The correspondence with two elements from a point to a point. -/
def twoPoints : (⟨PUnit.{1}, inferInstance⟩ : FiniteSet.{0}) ⟶ ⟨PUnit.{1}, inferInstance⟩ :=
  ⟨Bool, inferInstance, fun _ => PUnit.unit, fun _ => PUnit.unit⟩

/-- Non-example. The diagram on the chain `0 < 1` that sends the morphism to the
correspondence with two elements from a point to a point has no spatial refinement of
dimension zero. -/
theorem not_nonempty_spatialRefinement_twoPoints_zero :
    ¬ Nonempty (SpatialRefinement (PosetLax.arrowFunctor twoPoints) 0) := by
  rintro ⟨R⟩
  have h := source_injective_of_zero R (homOfLE (by decide) : (0 : Fin 2) ⟶ 1)
  rw [PosetLax.arrowFunctor_map] at h
  exact Bool.noConfusion (h (a₁ := true) (a₂ := false) rfl)

/-- Example. The same diagram has a spatial refinement of dimension one. -/
theorem nonempty_spatialRefinement_twoPoints_one :
    Nonempty (SpatialRefinement (PosetLax.arrowFunctor twoPoints) 1) :=
  nonempty_spatialRefinement (chainLengthLE_fin 1) _ 1 le_rfl

/-- Value. Every refinement of that diagram has degree two: every point of the sphere at `1`
other than the base point is the image of exactly two points of the sphere at `0`. -/
theorem card_map_fibre_twoPoints {k : ℕ}
    (R : SpatialRefinement (PosetLax.arrowFunctor twoPoints) k) (f : (0 : Fin 2) ⟶ 1)
    (q₀ : Fin k → unitInterval)
    (hq₀ : BoxMap.Wedge.mk PUnit.unit q₀ ≠ (BoxMap.Wedge.base : BoxMap.Wedge PUnit.{1} k)) :
    Nat.card {q : Fin k → unitInterval //
        R.diagram.map f.toPath (fun _ => 0, BoxMap.Wedge.mk PUnit.unit q) =
          BoxMap.Wedge.mk PUnit.unit q₀} = 2 := by
  have key : ∀ A : (⟨PUnit.{1}, inferInstance⟩ : FiniteSet.{0}) ⟶ ⟨PUnit.{1}, inferInstance⟩,
      A = twoPoints →
        Nat.card {a : A.carrier // A.source a = PUnit.unit ∧ A.target a = PUnit.unit} = 2 := by
    rintro A rfl
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun a => ⟨rfl, rfl⟩)]
    exact (Nat.card_eq_fintype_card (α := Bool)).trans Fintype.card_bool
  have hA : (PosetLax.arrowFunctor twoPoints).map (composePath f.toPath).toLoc = twoPoints := by
    rw [composePath_toPath]
    exact PosetLax.arrowFunctor_map twoPoints _
  exact (card_map_fibre R f.toPath (fun _ => 0) PUnit.unit PUnit.unit q₀ hq₀).trans (key _ hA)

/-- A set with one element, as an object of the Burnside category. -/
def point : FiniteSet.{0} :=
  ⟨PUnit.{1}, inferInstance⟩

/-- The data, on the chain `0 < 1 < 2`, of the diagram that sends every element to the set
with one element and every strict inequality to the identity correspondence. -/
def chainData : PosetLax.Data (Fin 3) FiniteSet.{0} where
  obj _ := point
  map _ := 𝟙 point
  mapComp _ _ := (Bicategory.leftUnitor (𝟙 point)).hom
  assoc {a b c d} h₁ h₂ h₃ := absurd (show a.val + 3 ≤ d.val from by
    have h₁' : a.val < b.val := h₁
    have h₂' : b.val < c.val := h₂
    have h₃' : c.val < d.val := h₃
    omega) (by have := d.isLt; omega)

/-- The diagram on the chain `0 < 1 < 2` with a set with one element at every object and the
identity correspondence on every morphism. -/
noncomputable def chainFunctor : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Fin 3))
  FiniteSet.{0} :=
  chainData.toFunctor

theorem chainFunctor_map {a b : LocallyDiscrete (Fin 3)} (g : a ⟶ b) :
    chainFunctor.map g = (𝟙 point : point ⟶ point) := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  by_cases h : a < b
  · exact chainData.toFunctor_map_of_lt g h
  · have hab : a = b := le_antisymm (leOfHom g.as) (not_lt.1 h)
    subst hab
    have hg : g = 𝟙 _ := Discrete.ext (Subsingleton.elim _ _)
    rw [hg]
    exact chainFunctor.map_id _

/-- The collection of the little boxes `[0, 1/2]^k`, one for every label, for a correspondence
with an injective source map. -/
noncomputable def halfBoxes (k : ℕ) {X Y : FiniteSet.{0}} (A : X ⟶ Y)
    (h : Function.Injective A.source) : BoxMap.Config k A.source :=
  BoxMap.Config.ofCoord A.source (fun _ _ => 0) (fun _ _ => 1 / 2) (fun _ _ => le_rfl)
    (fun _ _ => by norm_num) (fun _ _ => by norm_num) fun _ _ hab hab' => absurd (h hab') hab

/-- The point of the sphere of dimension two with both coordinates equal to `r`. -/
def diagonalPoint (r : unitInterval) : BoxMap.Wedge point.carrier 2 :=
  BoxMap.Wedge.mk PUnit.unit fun _ => r

/-- The box map of the box `[0, 1/2]^2` doubles the coordinates of the point `(3/8, 3/8)`. -/
theorem induced_halfBoxes_three_eighths (A : point ⟶ point) (hA : A = 𝟙 point)
    (h : Function.Injective A.source) :
    BoxMap.induced A.source A.target (halfBoxes 2 A h) (diagonalPoint ⟨3 / 8, by norm_num⟩) =
      diagonalPoint ⟨3 / 4, by norm_num⟩ := by
  subst hA
  have hp : ∀ j : Fin 2, (halfBoxes 2 (𝟙 point) h).lower PUnit.unit j < (3 / 8 : ℝ) ∧
      (3 / 8 : ℝ) < (halfBoxes 2 (𝟙 point) h).upper PUnit.unit j := fun j => by
    change (0 : ℝ) < 3 / 8 ∧ (3 / 8 : ℝ) < 1 / 2
    norm_num
  refine (BoxMap.induced_mk_of_mem _ _ (halfBoxes 2 (𝟙 point) h) PUnit.unit
    (fun _ => ⟨3 / 8, by norm_num⟩) hp).trans ?_
  refine congrArg (BoxMap.Wedge.mk PUnit.unit) (funext fun j => Subtype.ext ?_)
  rw [BoxMap.coe_rescale_of_mem _ _ j ((halfBoxes 2 (𝟙 point) h).lower_lt_upper PUnit.unit j)
    (hp j).1.le (hp j).2.le]
  change ((3 / 8 : ℝ) - 0) / (1 / 2 - 0) = 3 / 4
  norm_num

/-- The box map of the box `[0, 1/2]^2` sends the point `(3/4, 3/4)` to the base point. -/
theorem induced_halfBoxes_three_quarters (A : point ⟶ point) (hA : A = 𝟙 point)
    (h : Function.Injective A.source) :
    BoxMap.induced A.source A.target (halfBoxes 2 A h) (diagonalPoint ⟨3 / 4, by norm_num⟩) =
      BoxMap.Wedge.base := by
  subst hA
  refine BoxMap.induced_mk_of_forall_not _ _ _ _ _ fun a _ ha => ?_
  have h0 := (ha 0).2
  change (3 / 4 : ℝ) < 1 / 2 at h0
  norm_num at h0

/-- Example. A spatial refinement need not commute. The diagram on the chain `0 < 1 < 2` with
a set with one element at every object has a refinement of dimension two in which the map of
every non-identity morphism is the box map of the box `[0, 1/2]^2`; the composite of the maps
of `0 < 1` and of `1 < 2` sends the point `(3/8, 3/8)` to the base point, and the map of
`0 < 2` does not. -/
theorem exists_not_commutative :
    ∃ (R : SpatialRefinement chainFunctor 2) (f : (0 : Fin 3) ⟶ 1) (g : (1 : Fin 3) ⟶ 2)
      (a : BoxMap.Wedge (chainFunctor.obj ⟨0⟩).carrier 2),
      mapOf R g (mapOf R f a) ≠ mapOf R (f ≫ g) a := by
  have hinj : ∀ {a b : LocallyDiscrete (Fin 3)} (g : a ⟶ b),
      Function.Injective (chainFunctor.map g).source := fun g => by
    rw [chainFunctor_map g]
    exact fun _ _ h => h
  obtain ⟨R, hR⟩ := exists_mapOf_eq_induced (F := chainFunctor) (k := 2) (chainLengthLE_fin 2)
    (by norm_num) le_rfl fun x y f _ => halfBoxes 2 (ofPath chainFunctor f.toPath) (hinj _)
  have hval : ∀ {x y : Fin 3} (h : x ⟶ y), x ≠ y →
      mapOf R h (diagonalPoint ⟨3 / 8, by norm_num⟩) = diagonalPoint ⟨3 / 4, by norm_num⟩ ∧
        mapOf R h (diagonalPoint ⟨3 / 4, by norm_num⟩) = BoxMap.Wedge.base := fun h hne => by
    rw [hR h fun e => absurd e hne]
    exact ⟨induced_halfBoxes_three_eighths _ (chainFunctor_map _) _,
      induced_halfBoxes_three_quarters _ (chainFunctor_map _) _⟩
  refine ⟨R, homOfLE (by decide), homOfLE (by decide), diagonalPoint ⟨3 / 8, by norm_num⟩, ?_⟩
  rw [(hval _ (by decide)).1, (hval _ (by decide)).2, (hval _ (by decide)).1]
  intro h
  obtain ⟨j, hj | hj⟩ := (BoxMap.Wedge.mk_eq_base_iff _ _).1 h.symm
  · have h0 := congrArg Subtype.val hj
    change (3 / 4 : ℝ) = 0 at h0
    norm_num at h0
  · have h1 := congrArg Subtype.val hj
    change (3 / 4 : ℝ) = 1 at h1
    norm_num at h1

/-- Value. The composite of two collections of little boxes, labelled by the composite of two
correspondences: the box of a pair `(b, a)` is the box of `b`, shrunk into the box of `a` by
the affine map that identifies the unit box with the box of `a`. -/
theorem boxComp_lower_upper {X Y Z : FiniteSet.{u}} {A : X ⟶ Y} {B : Y ⟶ Z}
    (e₂ : BoxMap.Config k B.source) (e₁ : BoxMap.Config k A.source) (c : (A ≫ B).carrier)
    (j : Fin k) :
    (boxComp e₂ e₁).lower c j =
        e₁.lower c.1.2 j + (e₁.upper c.1.2 j - e₁.lower c.1.2 j) * e₂.lower c.1.1 j ∧
      (boxComp e₂ e₁).upper c j =
        e₁.lower c.1.2 j + (e₁.upper c.1.2 j - e₁.lower c.1.2 j) * e₂.upper c.1.1 j :=
  ⟨rfl, rfl⟩

/-- Property. The box map of the composite of two collections of little boxes is the composite
of their box maps. -/
theorem induced_boxComp_eq {X Y Z : FiniteSet.{u}} {A : X ⟶ Y} {B : Y ⟶ Z}
    (e₂ : BoxMap.Config k B.source) (e₁ : BoxMap.Config k A.source) :
    BoxMap.induced (A ≫ B).source (A ≫ B).target (boxComp e₂ e₁) =
      BoxMap.induced B.source B.target e₂ ∘ BoxMap.induced A.source A.target e₁ :=
  funext fun z => induced_boxComp e₂ e₁ z

/-- Value. A collection of little boxes relabelled along a 2-morphism `η`: the box of `η a` is
the box of `a`, and the box map is the same. -/
theorem relabel_lower_upper {X Y : FiniteSet.{u}} {A B : X ⟶ Y} (η : A ⟶ B)
    (e : BoxMap.Config k A.source) (a : A.carrier) :
    (relabel η e).lower (η.toEquiv a) = e.lower a ∧
      (relabel η e).upper (η.toEquiv a) = e.upper a ∧
      BoxMap.induced B.source B.target (relabel η e) =
        BoxMap.induced A.source A.target e :=
  ⟨relabel_lower η e a, relabel_upper η e a, ContinuousMap.ext fun z => induced_relabel η e z⟩

/-- The collection of little boxes of one morphism in a spatial refinement, labelled by the
correspondence of the morphism. -/
def boxesOf (R : SpatialRefinement F k) {x y : C} (f : x ⟶ y) :
    BoxMap.Config k (F.map f.toLoc).source :=
  relabel (castHom F (composePath_toPath f)) (R.boxes f.toPath fun _ => 0)

/-- Property. The map of a morphism is the disjoint box map of its collection of little
boxes. -/
theorem mapOf_eq_induced_boxesOf (R : SpatialRefinement F k) {x y : C} (f : x ⟶ y) :
    mapOf R f = BoxMap.induced (F.map f.toLoc).source (F.map f.toLoc).target (boxesOf R f) :=
  funext fun a => (R.map_eq f.toPath (fun _ => 0) a).trans (induced_relabel _ _ a).symm

/-- The composite of the sequence of two morphisms `f` and `g` is `f ≫ g`. -/
theorem comp_eq_composePath {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    f ≫ g = composePath (f.toPath.comp g.toPath) := by
  simp [composePath_toPath]

/-- Property. For two composable morphisms `f` and `g`, the collection of little boxes of the
sequence `f, g` is, at the parameter `0`, the composite of the collections of `f` and of `g`,
labelled through the structure 2-morphism of the diagram, and, at the parameter `1`, the
collection of `f ≫ g`. -/
theorem boxes_comp_zero_one (R : SpatialRefinement F k) {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    R.boxes (f.toPath.comp g.toPath) (fun _ => 0) =
        relabel (compHom F f g _ (comp_eq_composePath f g))
          (boxComp (boxesOf R g) (boxesOf R f)) ∧
      R.boxes (f.toPath.comp g.toPath) (fun _ => 1) =
        relabel (castHom F (comp_eq_composePath f g)) (boxesOf R (f ≫ g)) := by
  constructor
  · have hz : R.boxes (f.toPath.comp g.toPath) (fun _ => 0) = _ :=
      R.boxes_zero Quiver.Path.nil f g Quiver.Path.nil (fun _ => 0) rfl
    rw [hz]
    unfold boxesOf
    rw [relabel_compHom_castHom_right, relabel_compHom_castHom_left]
    rfl
  · have ho : R.boxes (f.toPath.comp g.toPath) (fun _ => 1) = _ :=
      R.boxes_one Quiver.Path.nil f g Quiver.Path.nil (fun _ => 1) rfl
    rw [ho]
    unfold boxesOf
    rw [relabel_castHom_castHom]
    congr 2
    funext j
    exact j.elim0

/-- Value. The empty sequence has the full boxes: for every element of `F x` the box with its
label, which the unit 2-morphism of the diagram gives, is the whole unit box. -/
theorem boxes_nil_lower_upper (R : SpatialRefinement F k) (x : C)
    (a : (𝟙 (F.obj ⟨x⟩) : F.obj ⟨x⟩ ⟶ F.obj ⟨x⟩).carrier) :
    (R.boxes (Quiver.Path.nil : Quiver.Path x x) fun _ => 0).lower ((F.mapId ⟨x⟩).toEquiv a) = 0 ∧
      (R.boxes (Quiver.Path.nil : Quiver.Path x x) fun _ => 0).upper
        ((F.mapId ⟨x⟩).toEquiv a) = 1 := by
  rw [R.boxes_nil]
  exact ⟨relabel_lower _ _ a, relabel_upper _ _ a⟩

/-- Value. The collection of little boxes of an identity morphism consists of the full boxes,
labelled through the unit 2-morphism of the diagram: a strictly unitary diagram is refined
strictly on the identities. -/
theorem boxesOf_id (R : SpatialRefinement F k) (x : C) :
    boxesOf R (𝟙 x) = relabel (F.mapId ⟨x⟩) (unitBox k (F.obj ⟨x⟩)) := by
  have h := R.boxes_id_last (Quiver.Path.nil : Quiver.Path x x) fun _ => 0
  have h' : R.boxes (𝟙 x : x ⟶ x).toPath (fun _ => 0) = _ := h
  rw [boxesOf, h', R.boxes_nil]
  exact (relabel_castHom_castHom F _ _ _).trans rfl

/-- Property. The map of an identity morphism is the identity map. -/
theorem mapOf_id (R : SpatialRefinement F k) (x : C)
    (a : BoxMap.Wedge (F.obj ⟨x⟩).carrier k) : mapOf R (𝟙 x) a = a := by
  rw [mapOf_eq_induced_boxesOf, boxesOf_id]
  exact (induced_relabel _ _ a).trans (induced_unitBox _ a)

/-- Value. An identity between two morphisms may be removed from a sequence: the collection
of little boxes of the sequence `f, 𝟙, g` at the parameters `(s, t)` is the collection of the
sequence `f, g` at the parameter `s t`. -/
theorem boxes_id_between (R : SpatialRefinement F k) {x y z : C} (f : x ⟶ y) (g : y ⟶ z)
    (s t : unitInterval) :
    R.boxes (f.toPath.comp ((𝟙 y : y ⟶ y).toPath.comp g.toPath)) ![s, t] =
      relabel (castHom F (composePath_id_middle f.toPath g.toPath))
        (R.boxes (f.toPath.comp g.toPath) fun _ => s * t) := by
  have h := R.boxes_id_middle f.toPath g.toPath (fun i => if i = 0 then s else t)
    (by simp) (by simp)
  have e₁ : (fun j : Fin ((f.toPath.comp ((𝟙 y : y ⟶ y).toPath.comp g.toPath)).length - 1) =>
      if (j : ℕ) = 0 then s else t) = ![s, t] := by
    funext j
    fin_cases j <;> rfl
  have e₂ : (fun j : Fin ((f.toPath.comp g.toPath).length - 1) =>
      HomotopyCoherentDiagram.merge (f.toPath.length - 1) (fun i => if i = 0 then s else t) j) =
        fun _ => s * t := by
    funext j
    fin_cases j
    rfl
  rw [e₁, e₂] at h
  exact h

/-- Property (Observation 4.12). The collections of little boxes of the sequences of
non-identity morphisms determine all the collections: the empty sequence and the sequences
with identities are reduced to them. -/
theorem boxes_eq_of_noIdentity (R R' : SpatialRefinement F k)
    (h : ∀ {x y : C} (p : Quiver.Path x y), NoIdentity p → R.boxes p = R'.boxes p)
    {x y : C} (p : Quiver.Path x y) : R.boxes p = R'.boxes p := by
  suffices key : ∀ (n : ℕ) {x y : C} (p : Quiver.Path x y), p.length = n →
      R.boxes p = R'.boxes p from key _ p rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y p hn
    by_cases hp : NoIdentity p
    · exact h p hp
    · obtain ⟨w, p₁, q₁, rfl⟩ := HomotopyCoherentDiagram.exists_eq_comp_id_comp p hp
      have hlen : (p₁.comp ((𝟙 w : w ⟶ w).toPath.comp q₁)).length =
          p₁.length + (1 + q₁.length) := by
        rw [Quiver.Path.length_comp, Quiver.Path.length_comp]
        rfl
      ext1 t
      obtain ⟨t', rfl⟩ := HomotopyCoherentDiagram.exists_eq_restrict t
      by_cases h1 : p₁.length = 0
      · obtain rfl := Quiver.Path.eq_of_length_zero p₁ h1
        obtain rfl := Quiver.Path.eq_nil_of_length_zero p₁ h1
        rw [Quiver.Path.nil_comp, R.boxes_id_first, R'.boxes_id_first,
          ih q₁.length (by omega) q₁ rfl]
      · by_cases h2 : q₁.length = 0
        · obtain rfl := Quiver.Path.eq_of_length_zero q₁ h2
          obtain rfl := Quiver.Path.eq_nil_of_length_zero q₁ h2
          have h3 := ih p₁.length (by omega) p₁ rfl
          exact (R.boxes_id_last p₁ t').trans
            ((congrArg (fun φ : C(_, _) => relabel _ (φ _)) h3).trans
              (R'.boxes_id_last p₁ t').symm)
        · rw [R.boxes_id_middle p₁ q₁ t' h1 h2, R'.boxes_id_middle p₁ q₁ t' h1 h2,
            ih (p₁.comp q₁).length (by rw [Quiver.Path.length_comp]; omega) (p₁.comp q₁) rfl]

/-- Property (Observation 4.12). The collections of the sequences of non-identity morphisms
determine the diagram: two spatial refinements whose collections of little boxes agree on the
sequences of non-identity morphisms have the same diagram. -/
theorem diagram_eq_of_boxes_eq (R R' : SpatialRefinement F k)
    (h : ∀ {x y : C} (p : Quiver.Path x y), NoIdentity p → R.boxes p = R'.boxes p) :
    R.diagram = R'.diagram := by
  have key : ∀ {x y : C} (p : Quiver.Path x y), R.diagram.map p = R'.diagram.map p := fun p =>
    HomotopyCoherentDiagram.map_eq_of_noIdentity _ _
      (fun q hq => by ext ⟨t, a⟩; rw [R.map_eq, R'.map_eq, h q hq]) p
  obtain ⟨D, b, m, n, z, o, i₁, i₂, i₃⟩ := R
  obtain ⟨D', b', m', n', z', o', i₁', i₂', i₃'⟩ := R'
  obtain ⟨f, _, _, _, _, _, _, _⟩ := D
  obtain ⟨f', _, _, _, _, _, _, _⟩ := D'
  have : @f = @f' := by
    funext x y p
    exact key p
  subst this
  rfl

/-- In dimension one, the order of two little intervals with the same source does not change
along a path of collections. -/
theorem upper_lt_lower_iff_of_path {A X : Type*} {s : A → X}
    (e : C(unitInterval, BoxMap.Config 1 s)) (a b : A) (hs : s a = s b) :
    (e 0).upper a 0 < (e 0).lower b 0 ↔ (e 1).upper a 0 < (e 1).lower b 0 := by
  by_cases hab : a = b
  · subst hab
    exact iff_of_false (fun h => lt_asymm h ((e 0).lower_lt_upper a 0))
      fun h => lt_asymm h ((e 1).lower_lt_upper a 0)
  have hl : ∀ c : A, Continuous fun r => (e r).lower c 0 :=
    fun c => (continuous_apply 0).comp ((continuous_apply c).comp
      (BoxMap.Config.continuous_lower.comp e.continuous))
  have hu : ∀ c : A, Continuous fun r => (e r).upper c 0 :=
    fun c => (continuous_apply 0).comp ((continuous_apply c).comp
      (BoxMap.Config.continuous_upper.comp e.continuous))
  have hopen : IsOpen {r : unitInterval | (e r).upper a 0 < (e r).lower b 0} :=
    isOpen_lt (hu a) (hl b)
  have hcompl : {r : unitInterval | (e r).upper a 0 < (e r).lower b 0}ᶜ =
      {r : unitInterval | (e r).upper b 0 < (e r).lower a 0} := by
    ext r
    change ¬ (e r).upper a 0 < (e r).lower b 0 ↔ (e r).upper b 0 < (e r).lower a 0
    constructor
    · intro h
      obtain ⟨j, hj | hj⟩ := (e r).exists_lt_of_ne hab hs
      · obtain rfl : j = 0 := Subsingleton.elim _ _
        exact absurd hj h
      · obtain rfl : j = 0 := Subsingleton.elim _ _
        exact hj
    · intro h h'
      have h1 := (e r).lower_lt_upper a 0
      have h2 := (e r).lower_lt_upper b 0
      linarith
  have hclosed : IsClosed {r : unitInterval | (e r).upper a 0 < (e r).lower b 0} := by
    rw [← isOpen_compl_iff, hcompl]
    exact isOpen_lt (hu b) (hl a)
  rcases isClopen_iff.1 ⟨hclosed, hopen⟩ with h | h
  · exact iff_of_false (fun h0 => (h ▸ h0 : (0 : unitInterval) ∈ (∅ : Set unitInterval)))
      fun h1 => (h ▸ h1 : (1 : unitInterval) ∈ (∅ : Set unitInterval))
  · exact iff_of_true (h ▸ Set.mem_univ (0 : unitInterval) :
        (0 : unitInterval) ∈ {r : unitInterval | (e r).upper a 0 < (e r).lower b 0})
      (h ▸ Set.mem_univ (1 : unitInterval) :
        (1 : unitInterval) ∈ {r : unitInterval | (e r).upper a 0 < (e r).lower b 0})

/-- The composite of the correspondences of two composable morphisms `f` and `g`. -/
abbrev compOf (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u}) {x y z : C}
    (f : x ⟶ y) (g : y ⟶ z) : F.obj ⟨x⟩ ⟶ F.obj ⟨z⟩ :=
  F.map f.toLoc ≫ F.map g.toLoc

/-- Property. In dimension one the structure 2-morphisms of a diagram with a spatial refinement
keep the order of the little intervals. Let `f` and `g` be composable morphisms, and let `c`
and `c'` be two elements of the composite of the correspondences of `f` and of `g` with the
same source. The interval of `c` lies to the left of the interval of `c'` in the composite of
the collections of `f` and of `g` if and only if, in the collection of `f ≫ g`, the interval
of the image of `c` under the structure 2-morphism lies to the left of the interval of the
image of `c'`. -/
theorem upper_lt_lower_mapComp_iff (R : SpatialRefinement F 1) {x y z : C} (f : x ⟶ y)
    (g : y ⟶ z) (c c' : (compOf F f g).carrier)
    (hc : (compOf F f g).source c = (compOf F f g).source c') :
    (boxComp (boxesOf R g) (boxesOf R f)).upper c 0 <
        (boxComp (boxesOf R g) (boxesOf R f)).lower c' 0 ↔
      (boxesOf R (f ≫ g)).upper ((F.mapComp f.toLoc g.toLoc).toEquiv c) 0 <
        (boxesOf R (f ≫ g)).lower ((F.mapComp f.toLoc g.toLoc).toEquiv c') 0 := by
  obtain ⟨h0, h1⟩ := boxes_comp_zero_one R f g
  have hsrc : ∀ d, (F.map (composePath (f.toPath.comp g.toPath)).toLoc).source
      ((compHom F f g _ (comp_eq_composePath f g)).toEquiv d) =
        (F.map f.toLoc ≫ F.map g.toLoc).source d :=
    fun d => (compHom F f g _ (comp_eq_composePath f g)).source_comm d
  have key := upper_lt_lower_iff_of_path
    ((R.boxes (f.toPath.comp g.toPath)).comp
      ⟨fun r _ => r, continuous_pi fun _ => continuous_id⟩)
    ((compHom F f g _ (comp_eq_composePath f g)).toEquiv c)
    ((compHom F f g _ (comp_eq_composePath f g)).toEquiv c')
    ((hsrc c).trans (hc.trans (hsrc c').symm))
  have e0 : ((R.boxes (f.toPath.comp g.toPath)).comp
      ⟨fun r _ => r, continuous_pi fun _ => continuous_id⟩) 0 =
        R.boxes (f.toPath.comp g.toPath) (fun _ => 0) := rfl
  have e1 : ((R.boxes (f.toPath.comp g.toPath)).comp
      ⟨fun r _ => r, continuous_pi fun _ => continuous_id⟩) 1 =
        R.boxes (f.toPath.comp g.toPath) (fun _ => 1) := rfl
  rw [e0, e1, h0, h1, relabel_upper, relabel_lower] at key
  rw [key]
  exact Iff.of_eq (congrArg₂ (· < ·)
    (congrFun (relabel_upper (castHom F (comp_eq_composePath f g)) (boxesOf R (f ≫ g))
      ((F.mapComp f.toLoc g.toLoc).toEquiv c)) 0)
    (congrFun (relabel_lower (castHom F (comp_eq_composePath f g)) (boxesOf R (f ≫ g))
      ((F.mapComp f.toLoc g.toLoc).toEquiv c')) 0))

/-- Example. Refinements of every dimension on the chain `0 < 1 < 2`, also of dimension one,
which is below the length of the chain. For any diagram on the chain and any choice of a
collection of little boxes for every morphism, there is a spatial refinement whose collections
on `0 < 1` and on `1 < 2` are the chosen ones and whose collection on `0 < 2` is their
composite, labelled through the structure 2-morphism of the diagram. -/
theorem exists_boxesOf_eq_chain
    (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Fin 3)) FiniteSet.{u})
    (e : ∀ ⦃x y : Fin 3⦄ (u : x ⟶ y), BoxMap.Config k (F.map u.toLoc).source) :
    ∃ R : SpatialRefinement F k, ∀ (f : (0 : Fin 3) ⟶ 1) (g : (1 : Fin 3) ⟶ 2),
      boxesOf R f = e f ∧ boxesOf R g = e g ∧
        boxesOf R (f ≫ g) = relabel (F.mapComp f.toLoc g.toLoc) (boxComp (e g) (e f)) := by
  obtain ⟨R, hR⟩ := exists_spatialRefinement_of_coherent (chainLengthLE_fin 2)
    (coherent_chainFamily F e)
  have hb : ∀ {x y : Fin 3} (h : x ⟶ y), x ≠ y →
      R.boxes h.toPath (fun _ => 0) = chainBoxes F e (composePath h.toPath) := fun h hne =>
    hR h.toPath ⟨(noIdentity_toPath h).2 fun e => absurd e hne, Nat.one_pos, Nat.le_succ 1⟩
      fun _ => 0
  refine ⟨R, fun f g => ⟨?_, ?_, ?_⟩⟩
  · rw [boxesOf, hb f (by decide)]
    exact relabel_chainBoxes_toPath f (by decide)
  · rw [boxesOf, hb g (by decide)]
    exact relabel_chainBoxes_toPath g (by decide)
  · rw [boxesOf, hb (f ≫ g) (by decide)]
    exact relabel_chainBoxes_toPath_comp f g (by decide) (by decide)

end SpatialRefinementSanity

end Burnside
