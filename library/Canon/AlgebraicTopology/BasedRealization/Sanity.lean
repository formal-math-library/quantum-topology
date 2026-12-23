/-
Tests for points of realisations and classifying spaces of groups.
-/
import Canon.AlgebraicTopology.BasedRealization
import Canon.Topology.ClassifyingSpace
import Canon.Lemmas.AlgebraicTopology.KanRealization.HomotopyGroups
import Canon.Lemmas.HigherCat.Nerve
import Canon.Topology.Homotopy.UnderOver
import Mathlib.Topology.Category.TopCat.Adjunctions
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Tests for based realisations

* The point at a vertex is natural, and the two vertices of the standard edge give two points.
* Based maps to a line are all based homotopic, those to two points are not. Based homotopy is
  finer than homotopy: the classes map onto the homotopy classes of underlying maps with a map
  for a comb space that identifies two different based classes.
* A map of simplicial sets gives a based map between realisations based at corresponding
  vertices, and the realisation of a point is its base point alone.
* The classifying space of a group is connected, and every based map from it to two points is
  constant, so that there is one based homotopy class of them; unless the group is trivial, it has
  more than one point, and its fundamental group is that group.
* For a discrete group the classifying space by the nerve is homeomorphic to `ClassifyingSpace`,
  the orbit space of the universal space.
-/

noncomputable section

universe u

open CategoryTheory Opposite

open scoped Simplicial

namespace BasedRealizationSanity

/-- The point at a vertex is natural in the simplicial set. -/
theorem map_realizationPoint {S T : SSet.{u}} (f : S ⟶ T) (v : S _⦋0⦌) :
    (SSet.toTop.map f).hom (SSet.realizationPoint v) = SSet.realizationPoint (f.app _ v) := by
  have h : SSet.yonedaEquiv.symm v ≫ f = SSet.yonedaEquiv.symm (f.app _ v) :=
    SSet.yonedaEquiv.injective (by simp)
  simp only [SSet.realizationPoint, ← h, Functor.map_comp]
  rfl

/-- The point at the vertex of the standard edge named by `i` is the vertex `i` of the
topological edge, so the two vertices give two points. -/
theorem realizationPoint_edge_ne :
    SSet.realizationPoint (SSet.stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 2)) ≠
      SSet.realizationPoint (SSet.stdSimplex.obj₀Equiv.{u}.symm (1 : Fin 2)) := by
  have key : ∀ i : Fin 2, SimplexCategory.toTopHomeo ⦋1⦌
      (SSet.realizationPoint (SSet.stdSimplex.obj₀Equiv.{u}.symm i)) =
        stdSimplex.vertex i := fun i => by
    have e : SSet.yonedaEquiv.symm (SSet.stdSimplex.obj₀Equiv.{u}.symm i) =
        SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_map]
      rfl
    rw [SSet.realizationPoint, e]
    erw [SimplexCategory.toTopHomeo_naturality_apply]
    rw [Subsingleton.elim (SimplexCategory.toTopHomeo ⦋0⦌ default) (stdSimplex.vertex 0)]
    simp
    rfl
  intro h
  have h' := congrArg (fun p : stdSimplex ℝ (Fin 2) => (p : Fin 2 → ℝ) 0)
    ((key 0).symm.trans ((congrArg _ h).trans (key 1)))
  simp [stdSimplex.vertex] at h'

/-- Every continuous map from the classifying space of a group to two points is constant, as
the nerve has one vertex. -/
theorem nerveClassifyingSpace_bool_constant (G : Type) [Group G]
    (f : C((AlgebraicTopology.nerveClassifyingSpace G).right, Bool))
    (x y : (AlgebraicTopology.nerveClassifyingSpace G).right) : f x = f y := by
  let X : SSet.{0} := nerve (SingleObj G)
  let v : Δ[0] ⟶ X := SSet.yonedaEquiv.symm (ComposableArrows.mk₀ (SingleObj.star G))
  let p : X ⟶ Δ[0] := SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)
  have hsub : Subsingleton (X _⦋0⦌) :=
    ⟨fun a b => nerveEquiv.injective (Subsingleton.elim (α := SingleObj G) _ _)⟩
  let T : TopCat.{0} := TopCat.of Bool
  let F : SSet.toTop.obj X ⟶ T := TopCat.ofHom f
  have hF : F = SSet.toTop.map (p ≫ v) ≫ F := by
    apply (sSetTopAdj.homEquiv X T).injective
    rw [sSetTopAdj.homEquiv_naturality_left,
      ← cancel_mono (TopCat.toSSetIsoConst T).hom, Category.assoc, Category.assoc]
    ext m a
    generalize ((sSetTopAdj.homEquiv X T) F ≫ (TopCat.toSSetIsoConst T).hom) = k
    have key : ∀ z, k.app m z =
        k.app _ (X.map (SimplexCategory.const ⦋0⦌ m.unop 0).op z) := fun z =>
      (ConcreteCategory.congr_hom (k.naturality (SimplexCategory.const ⦋0⦌ m.unop 0).op) z).symm
    exact (key a).trans ((congrArg _ (Subsingleton.elim _ _)).trans (key _).symm)
  have hF' : F = SSet.toTop.map p ≫ SSet.toTop.map v ≫ F := by
    rw [← Category.assoc, ← Functor.map_comp]
    exact hF
  change F x = F y
  exact (ConcreteCategory.congr_hom hF' x).trans
    ((congrArg (fun q => F (SSet.toTop.map v q))
      (Subsingleton.elim (SSet.toTop.map p x) (SSet.toTop.map p y))).trans
        (ConcreteCategory.congr_hom hF' y).symm)

/-- There is one based homotopy class of based maps from the classifying space of a group to two
points. -/
theorem subsingleton_homotopyClasses_bool (G : Type) [Group G] :
    Subsingleton (AlgebraicTopology.PointedHomotopyClasses
      (AlgebraicTopology.nerveClassifyingSpace G) (PointedTopCat.of Bool false)) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨f, rfl⟩ := Quot.exists_rep a
  obtain ⟨g, rfl⟩ := Quot.exists_rep b
  congr 1
  ext x
  have hf := nerveClassifyingSpace_bool_constant G f.right.hom x
    (AlgebraicTopology.nerveClassifyingSpace G).pt
  have hg := nerveClassifyingSpace_bool_constant G g.right.hom x
    (AlgebraicTopology.nerveClassifyingSpace G).pt
  exact hf.trans (((congrArg (fun h => h.hom PUnit.unit) (Under.w f)).trans
    (congrArg (fun h => h.hom PUnit.unit) (Under.w g)).symm).trans hg.symm)

/-- The classifying space is based at the point of a vertex: every vertex of the nerve gives its
base point. -/
theorem nerveClassifyingSpace_pt (G : Type u) [Group G]
    (v : (nerve (SingleObj G)) _⦋0⦌) :
    (AlgebraicTopology.nerveClassifyingSpace G).pt = SSet.realizationPoint v :=
  congrArg SSet.realizationPoint
    (nerveEquiv.injective (Subsingleton.elim (α := SingleObj G) _ _))

/-- The fundamental group of the classifying space of a group is the group. -/
theorem nonempty_pi_one_nerveClassifyingSpace (G : Type u) [Group G] :
    Nonempty (HomotopyGroup.Pi 1 (AlgebraicTopology.nerveClassifyingSpace G).right
      (AlgebraicTopology.nerveClassifyingSpace G).pt ≃* G) := by
  have : SSet.KanComplex (nerve (SingleObj G)) := HigherCat.kanComplex_nerve_of_groupoid _
  let v : (nerve (SingleObj G)) _⦋0⦌ := ComposableArrows.mk₀ (SingleObj.star G)
  have hv : ∀ w : (nerve (SingleObj G)) _⦋0⦌, w = v := fun w =>
    nerveEquiv.injective (Subsingleton.elim (α := SingleObj G) _ _)
  let val : ComposableArrows (SingleObj G) 1 → G := fun s => s.map' 0 1
  refine SSet.nonempty_pi_mulEquiv (v := v) (n := 0) (fun s => (val s.1)⁻¹) (fun g => ?_)
    (fun y _ a b c ha hb hc => ?_) fun s hs => ?_
  · exact ⟨⟨ComposableArrows.mk₁ (C := SingleObj G) (X₀ := SingleObj.star G)
      (X₁ := SingleObj.star G) g⁻¹, fun i => (hv _).trans (hv _).symm⟩, inv_inv g⟩
  · let z : ComposableArrows (SingleObj G) 2 := y
    have ha' : val a.1 = z.map' 0 1 := by rw [← ha]; rfl
    have hb' : val b.1 = z.map' 1 2 := by rw [← hb]; rfl
    have hc' : val c.1 = z.map' 0 2 := by rw [← hc]; rfl
    have h : z.map' 0 2 = z.map' 1 2 * z.map' 0 1 :=
      (z.map'_comp 0 1 2).trans (SingleObj.comp_as_mul G _ _)
    change (val a.1)⁻¹ * (val b.1)⁻¹ = (val c.1)⁻¹
    rw [ha', hb', hc', h, mul_inv_rev]
  · refine ⟨SSet.constSimplex v 2, ?_, fun i _ => SSet.δ_constSimplex v i⟩
    rw [SSet.δ_constSimplex]
    refine ComposableArrows.ext₁ (Subsingleton.elim (α := SingleObj G) _ _)
      (Subsingleton.elim (α := SingleObj G) _ _) ?_
    have he : val s.1 = 1 := inv_eq_one.1 hs
    have hc : val (SSet.constSimplex v 1) = 1 := rfl
    simp only [val] at he hc
    change (SSet.constSimplex v 1 : ComposableArrows (SingleObj G) 1).map' 0 1 = _
    rw [hc]
    simp [ComposableArrows.hom, he]

/-- The classifying space of a group with two elements at least has a point besides its base
point, the middle of the edge of an element other than `1`: it is not that of the trivial
group. -/
theorem exists_ne_pt_nerveClassifyingSpace (G : Type) [Group G] [Nontrivial G] :
    ∃ x : (AlgebraicTopology.nerveClassifyingSpace G).right,
      x ≠ (AlgebraicTopology.nerveClassifyingSpace G).pt := by
  classical
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  let X : SSet.{0} := nerve (SingleObj G)
  let T : TopCat.{0} := TopCat.trivial.obj Bool
  let P : ∀ m : SimplexCategoryᵒᵖ, X.obj m → stdSimplex ℝ (Fin (m.unop.len + 1)) → Prop :=
    fun m σ p => ∀ i j : Fin (m.unop.len + 1), ∀ h : i ≤ j,
      (p : Fin _ → ℝ) i ≠ 0 → (p : Fin _ → ℝ) j ≠ 0 → (σ.map (homOfLE h) : G) = 1
  have nat : ∀ {m l : SimplexCategoryᵒᵖ} (f : m ⟶ l) (σ : X.obj m) (p),
      P l (X.map f σ) p ↔ P m σ (stdSimplex.map f.unop p) := by
    intro m l f σ p
    have supp : ∀ i, (stdSimplex.map f.unop p : Fin _ → ℝ) i ≠ 0 ↔
        ∃ a, f.unop a = i ∧ (p : Fin _ → ℝ) a ≠ 0 := fun i => by
      rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, ne_eq]
      refine (not_congr (Finset.sum_eq_zero_iff_of_nonneg fun a _ => p.2.1 a)).trans ?_
      simp
      rfl
    constructor
    · intro H i j h hi hj
      obtain ⟨a, rfl, ha⟩ := (supp i).1 hi
      obtain ⟨b, rfl, hb⟩ := (supp j).1 hj
      rcases le_total a b with hab | hab
      · exact H a b hab ha hb
      · have e := le_antisymm h (f.unop.toOrderHom.monotone hab)
        have hx : ∀ i j (h : i ≤ j), i = j → (σ.map (homOfLE h) : G) = 1 := fun i j h hij => by
          subst hij
          exact σ.map_id i
        exact hx _ _ h e
    · intro H a b hab ha hb
      exact H _ _ (f.unop.toOrderHom.monotone hab) ((supp _).2 ⟨a, rfl, ha⟩)
        ((supp _).2 ⟨b, rfl, hb⟩)
  let k : X ⟶ TopCat.toSSet.obj T :=
    { app := fun m => TypeCat.ofHom fun σ => (T.toSSetObjEquiv m).symm
        ⟨fun p => decide (P m σ p), continuous_top⟩
      naturality := fun m l f => by
        ext σ
        apply (T.toSSetObjEquiv l).injective
        refine ContinuousMap.ext fun p => ?_
        change decide (P l (X.map f σ) p) = decide (P m σ (stdSimplex.map f.unop p))
        exact decide_eq_decide.2 (nat f σ p) }
  let F := (sSetTopAdj.homEquiv X T).symm k
  have key : ∀ (n : ℕ) (σ : X _⦋n⦌) (p : stdSimplex ℝ (Fin (n + 1))),
      F ((SSet.toTop.map (SSet.yonedaEquiv.symm σ)).hom
        ((SimplexCategory.toTopHomeo ⦋n⦌).symm p)) = decide (P (op ⦋n⦌) σ p) := by
    intro n σ p
    have e : (k.app (op ⦋n⦌) σ).down =
        ((sSetTopAdj.unit.app X).app (op ⦋n⦌) σ).down ≫ F := by
      conv_lhs => rw [show k = sSetTopAdj.unit.app X ≫ TopCat.toSSet.map F from
        ((sSetTopAdj.homEquiv X T).apply_symm_apply k).symm.trans
          (sSetTopAdj.homEquiv_unit _ _ _)]
      rfl
    rw [sSetTopAdj_unit_app_app_down] at e
    exact (ConcreteCategory.congr_hom e (ULift.up p)).symm
  let v : X _⦋0⦌ := ComposableArrows.mk₀ (SingleObj.star G)
  let e : X _⦋1⦌ := ComposableArrows.mk₁ (X₀ := SingleObj.star G) (X₁ := SingleObj.star G) g
  let mid : stdSimplex ℝ (Fin 2) := ⟨fun _ => 1 / 2, fun _ => by norm_num, by simp⟩
  refine ⟨(SSet.toTop.map (SSet.yonedaEquiv.symm e)).hom
    ((SimplexCategory.toTopHomeo ⦋1⦌).symm mid), fun h => hg ?_⟩
  have hd : (default : |(Δ[0] : SSet.{0})|) = (SimplexCategory.toTopHomeo ⦋0⦌).symm default :=
    Subsingleton.elim _ _
  have h1 : decide (P (op ⦋1⦌) e mid) = decide (P (op ⦋0⦌) v default) := by
    refine (key 1 e mid).symm.trans
      ((congrArg (fun x => F x) h).trans (Eq.trans ?_ (key 0 v default)))
    show F ((SSet.toTop.map (SSet.yonedaEquiv.symm v)).hom default) = _
    rw [hd]
  have h2 : P (op ⦋0⦌) v default := fun _ _ _ _ _ => rfl
  have h3 := (decide_eq_decide.1 h1).2 h2 (0 : Fin 2) (1 : Fin 2) (Fin.zero_le _)
    (by show (1 / 2 : ℝ) ≠ 0; norm_num) (by show (1 / 2 : ℝ) ≠ 0; norm_num)
  exact h3

/-- Based at its two vertices, the standard edge gives two different base points. -/
theorem pointedRealization_edge_ne :
    (SSet.pointedRealization (SSet.stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 2))).pt ≠
      (SSet.pointedRealization (SSet.stdSimplex.obj₀Equiv.{u}.symm (1 : Fin 2))).pt :=
  realizationPoint_edge_ne

/-- The realised standard point has one point only, so it does not matter which of its points
`SSet.realizationPoint` takes the image of. -/
theorem map_eq_realizationPoint {X : SSet.{u}} (v : X _⦋0⦌) (x : SSet.toTop.obj Δ[0]) :
    (SSet.toTop.map (SSet.yonedaEquiv.symm v)).hom x = SSet.realizationPoint v :=
  congrArg _ (Subsingleton.elim x default)

/-- The based realisation of the point is the base point alone: no point is adjoined. -/
theorem pointedRealization_point_eq_pt
    (x : (SSet.pointedRealization (SSet.stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 1))).right) :
    x = (SSet.pointedRealization (SSet.stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 1))).pt :=
  @Subsingleton.elim (SSet.toTop.obj (Δ[0] : SSet.{u})) inferInstance _ _

/-- A map of simplicial sets carrying one vertex to the other realises to a based map. -/
theorem exists_pointedRealization_map {S T : SSet.{u}} (f : S ⟶ T) (v : S _⦋0⦌) (w : T _⦋0⦌)
    (h : f.app _ v = w) :
    ∃ g : SSet.pointedRealization v ⟶ SSet.pointedRealization w,
      g.right = SSet.toTop.map f := by
  subst h
  exact ⟨Under.homMk (SSet.toTop.map f) (by ext; exact map_realizationPoint f v), rfl⟩

/-- Forgetting the base point is well defined on based homotopy classes: based maps in one class
have homotopic underlying maps. -/
theorem homotopic_of_pointedHomotopyClasses_eq {X Y : PointedTopCat.{u}} (f g : X ⟶ Y)
    (h : (Quot.mk _ f : AlgebraicTopology.PointedHomotopyClasses X Y) = Quot.mk _ g) :
    f.right.hom.Homotopic g.right.hom := by
  have hQ := congrArg (Quot.lift (fun k : X ⟶ Y => Quot.mk ContinuousMap.Homotopic k.right.hom)
    (by
      rintro _ _ ⟨_, _, a, m₁, m₂, b, ⟨H⟩⟩
      exact Quot.sound ((ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl b.right.hom)
        ⟨H.toHomotopy⟩).comp (ContinuousMap.Homotopic.refl a.right.hom)))) h
  exact (Equivalence.eqvGen_iff ⟨ContinuousMap.Homotopic.refl, fun h => h.symm,
    fun h h' => h.trans h'⟩).1 (Quot.eqvGen_exact hQ)

/-- A convergent sequence with its limit. -/
def sequence : Set ℝ :=
  insert 0 (Set.range fun n : ℕ => (1 : ℝ) / (n + 1))

/-- The comb: the base segment with a tooth at each point of the sequence. -/
def comb : Set (ℝ × ℝ) :=
  {p | p.2 = 0 ∨ p.1 ∈ sequence}

/-- Based homotopy is finer than homotopy: maps of the sequence to the comb, based at the tip of
its last tooth, are all homotopic, while they form two based classes at least. -/
theorem exists_nontrivial_pointedHomotopyClasses_of_all_homotopic :
    ∃ X Y : PointedTopCat.{0}, (∀ f g : X ⟶ Y, f.right.hom.Homotopic g.right.hom) ∧
      ∃ a b : AlgebraicTopology.PointedHomotopyClasses X Y, a ≠ b := by
  classical
  let z : sequence := ⟨0, Set.mem_insert _ _⟩
  let y : comb := ⟨(0, 1), Or.inr z.2⟩
  let top : C(sequence, comb) := ⟨fun x => ⟨((x : ℝ), 1), Or.inr x.2⟩, by fun_prop⟩
  refine ⟨PointedTopCat.of sequence z, PointedTopCat.of comb y, fun f g => ?_,
    Quot.mk _ (Under.homMk (TopCat.ofHom top) (by ext; rfl)),
    Quot.mk _ (Under.homMk (TopCat.ofHom (ContinuousMap.const _ y)) (by ext; rfl)), ?_⟩
  · -- the comb contracts along its teeth and then along its base
    let flat : C(comb, comb) := ⟨fun p => ⟨((p : ℝ × ℝ).1, 0), Or.inl rfl⟩, by fun_prop⟩
    let origin : C(comb, comb) := ContinuousMap.const _ ⟨(0, 0), Or.inl rfl⟩
    have h₁ : (ContinuousMap.id comb).Homotopic flat :=
      ⟨{ toFun := fun p => ⟨((p.2 : ℝ × ℝ).1, (1 - (p.1 : ℝ)) * (p.2 : ℝ × ℝ).2),
          p.2.2.imp (fun h => by simp [h]) id⟩
         continuous_toFun := by fun_prop
         map_zero_left := fun x => by simp
         map_one_left := fun x => by simp [flat] }⟩
    have h₂ : flat.Homotopic origin :=
      ⟨{ toFun := fun p => ⟨((1 - (p.1 : ℝ)) * (p.2 : ℝ × ℝ).1, 0), Or.inl rfl⟩
         continuous_toFun := by fun_prop
         map_zero_left := fun x => by simp [flat]
         map_one_left := fun x => by simp [origin] }⟩
    have key : ∀ k : C(sequence, comb), k.Homotopic (origin.comp k) := fun k =>
      (h₁.trans h₂).comp (ContinuousMap.Homotopic.refl k)
    exact (key f.right.hom).trans ((key g.right.hom).symm)
  · -- the limit of the sequence, near which a based homotopy cannot leave the teeth
    let fst : C(comb, ℝ) := ⟨fun p => (p : ℝ × ℝ).1, by fun_prop⟩
    let v : C(sequence, comb) → Prop := fun f => ∀ᶠ x : sequence in nhds z, fst (f x) = (x : ℝ)
    have hv : ∀ f g : C(sequence, comb), f.BasedHomotopic g z y → (v f ↔ v g) := by
      rintro f g ⟨H⟩
      suffices ∀ᶠ x : sequence in nhds z, fst (f x) = fst (g x) from
        ⟨fun h => (h.and this).mono fun x hx => hx.2.symm.trans hx.1,
          fun h => (h.and this).mono fun x hx => hx.2.trans hx.1⟩
      let snd : C(comb, ℝ) := ⟨fun p => (p : ℝ × ℝ).2, by fun_prop⟩
      let K : C(unitInterval × sequence, comb) := H.toContinuousMap
      have hU : IsOpen (setOf fun p : unitInterval × sequence => 0 < snd (K p)) :=
        isOpen_lt continuous_const (by fun_prop)
      have hz : ∀ t : unitInterval, 0 < snd (K (t, z)) := fun t => by
        have e : K (t, z) = y := H.prop' t rfl
        rw [e]
        exact one_pos
      filter_upwards [isCompact_univ.eventually_forall_of_forall_eventually
        (P := fun (x : sequence) (t : unitInterval) => 0 < snd (K (t, x))) (x₀ := z) fun t _ =>
          (continuous_swap.tendsto (z, t)).eventually (hU.mem_nhds (hz t))] with x hx
      let P : C(unitInterval, ℝ) := ⟨fun t => fst (K (t, x)), by fun_prop⟩
      have hP : Set.range P ⊆ sequence := by
        rintro _ ⟨t, rfl⟩
        exact (K (t, x)).2.resolve_left (hx t trivial).ne'
      have hs : (sequence : Set ℝ).Countable := (Set.countable_range _).insert 0
      have e := (hs.mono hP).isTotallyDisconnected _ subset_rfl
        (isPreconnected_range P.continuous) ⟨0, rfl⟩ ⟨1, rfl⟩
      have e0 : K (0, x) = f x := H.apply_zero x
      have e1 : K (1, x) = g x := H.apply_one x
      show fst (f x) = fst (g x)
      rw [← e0, ← e1]
      exact e
    intro h
    have hQ := congrArg (Quot.lift (fun k : PointedTopCat.of sequence z ⟶ PointedTopCat.of comb y
      => v k.right.hom) (by
        rintro _ _ ⟨A, B, a, m₁, m₂, b, ⟨H⟩⟩
        refine propext (hv _ _ ⟨{
          toFun := fun p => b.right.hom (H (p.1, a.right.hom p.2))
          continuous_toFun := b.right.hom.continuous.comp (H.continuous.comp
            (continuous_fst.prodMk (a.right.hom.continuous.comp continuous_snd)))
          map_zero_left := fun x => congrArg b.right.hom (H.apply_zero _)
          map_one_left := fun x => congrArg b.right.hom (H.apply_one _)
          prop' := fun t x hx => ?_ }⟩)
        have ha : a.right.hom x = A.pt := by
          rw [Set.mem_singleton_iff.1 hx]
          exact congrArg (fun k => k.hom PUnit.unit) (Under.w a)
        show b.right.hom (H (t, a.right.hom x)) = y
        rw [ha, show H (t, A.pt) = B.pt from H.prop' t rfl]
        exact congrArg (fun k => k.hom PUnit.unit) (Under.w b))) h
    -- the sequence runs through the tips of distinct teeth, the constant map stays on the last
    have h₁ : v top := Filter.Eventually.of_forall fun x => rfl
    have h₂ : v (ContinuousMap.const _ y) :=
      (show v top = v (ContinuousMap.const _ y) from hQ) ▸ h₁
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 h₂
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    have hx : (1 : ℝ) / (n + 1) ∈ sequence := Or.inr ⟨n, rfl⟩
    have := hball (show (⟨_, hx⟩ : sequence) ∈ Metric.ball z ε by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      exact hn)
    exact (Nat.one_div_pos_of_nat (α := ℝ)).ne this

/-- Based maps from two points to two points, up to based homotopy, form two classes. -/
theorem pointedHomotopyClasses_bool :
    ∃ a b : AlgebraicTopology.PointedHomotopyClasses (PointedTopCat.of Bool false)
      (PointedTopCat.of Bool false), a ≠ b := by
  refine ⟨Quot.mk _ (Under.homMk (TopCat.ofHom (ContinuousMap.const Bool false)) (by ext; rfl)),
    Quot.mk _ (Under.homMk (TopCat.ofHom (ContinuousMap.id Bool)) (by ext; rfl)), fun h => ?_⟩
  let v : (PointedTopCat.of Bool false ⟶ PointedTopCat.of Bool false) → Bool :=
    fun f => f.right.hom true
  have hv : ∀ f g, HomRel.CompClosure PointedTopCat.homotopic f g → v f = v g := by
    rintro _ _ ⟨_, _, a, m₁, m₂, b, ⟨H⟩⟩
    have : DiscreteTopology (PointedTopCat.of Bool false).right :=
      inferInstanceAs (DiscreteTopology Bool)
    have : TotallyDisconnectedSpace
        ((CategoryTheory.Functor.id TopCat).obj (PointedTopCat.of Bool false).right) :=
      inferInstanceAs (TotallyDisconnectedSpace Bool)
    have := PreconnectedSpace.constant (α := unitInterval) inferInstance
      (f := fun t => b.right.hom (H (t, a.right.hom true)))
      (b.right.hom.continuous.comp (H.continuous.comp (by fun_prop))) (x := 0) (y := 1)
    exact ((congrArg b.right.hom (H.apply_zero _)).symm.trans this).trans
      (congrArg b.right.hom (H.apply_one _))
  exact Bool.noConfusion (congrArg (Quot.lift v hv) h : false = true)

/-- Based maps from two points to the line are all based homotopic: one class. -/
theorem subsingleton_pointedHomotopyClasses_real :
    Subsingleton (AlgebraicTopology.PointedHomotopyClasses (PointedTopCat.of Bool false)
      (PointedTopCat.of ℝ 0)) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨f, rfl⟩ := Quot.exists_rep a
  obtain ⟨g, rfl⟩ := Quot.exists_rep b
  let F : C(Bool, ℝ) := f.right.hom
  let G : C(Bool, ℝ) := g.right.hom
  have hf : F false = 0 := congrArg (fun h => h.hom PUnit.unit) (Under.w f)
  have hg : G false = 0 := congrArg (fun h => h.hom PUnit.unit) (Under.w g)
  refine CategoryTheory.Quotient.sound PointedTopCat.homotopic ⟨⟨
    { toFun := fun p => (1 - (p.1 : ℝ)) * F p.2 + (p.1 : ℝ) * G p.2
      continuous_toFun := by fun_prop
      map_zero_left := fun x => show (1 - ((0 : unitInterval) : ℝ)) * F x + _ * G x = F x by simp
      map_one_left := fun x => show (1 - ((1 : unitInterval) : ℝ)) * F x + _ * G x = G x by simp },
    fun t x hx => ?_⟩⟩
  rw [Set.mem_singleton_iff] at hx ⊢
  subst hx
  show (1 - (t : ℝ)) * F false + (t : ℝ) * G false = 0
  simp [hf, hg]

/-! ### Agreement with the orbit space of the universal space -/

section Orbit

variable {G : Type u} [Group G]

/-- A nerve simplex composes: the arrow over `i ≤ k` is the product of those over `j ≤ k` and
`i ≤ j`. -/
theorem nerve_map_mul {n : ℕ} (σ : ComposableArrows (SingleObj G) n) {i j k : Fin (n + 1)}
    (h : i ≤ j) (h' : j ≤ k) :
    (σ.map (homOfLE (h.trans h')) : G) = σ.map (homOfLE h') * σ.map (homOfLE h) :=
  σ.map_comp (homOfLE h) (homOfLE h')

/-- The homogeneous coordinates of a nerve simplex, the first being `1`. -/
def coords {n : ℕ} (σ : ComposableArrows (SingleObj G) n) (i : Fin (n + 1)) : G :=
  (show G from σ.map (homOfLE (Fin.zero_le i)))⁻¹

/-- The nerve simplex with given homogeneous coordinates. -/
def ofCoords {n : ℕ} (g : Fin (n + 1) → G) : ComposableArrows (SingleObj G) n where
  obj _ := SingleObj.star G
  map {i j} _ := (g j)⁻¹ * g i
  map_id i := inv_mul_cancel (g i)
  map_comp {i j k} _ _ := show _ = (g k)⁻¹ * g j * ((g j)⁻¹ * g i) by group

/-- A nerve simplex is determined by its coordinates. -/
theorem ofCoords_coords {n : ℕ} (σ : ComposableArrows (SingleObj G) n) :
    ofCoords (coords σ) = σ := by
  refine CategoryTheory.Functor.hext (fun _ => Subsingleton.elim (α := SingleObj G) _ _)
    fun i j f => heq_of_eq ?_
  change ((show G from σ.map (homOfLE (Fin.zero_le j)))⁻¹)⁻¹ *
    (show G from σ.map (homOfLE (Fin.zero_le i)))⁻¹ = σ.map f
  rw [inv_inv, mul_inv_eq_iff_eq_mul]
  exact nerve_map_mul σ (Fin.zero_le i) (leOfHom f)

/-- Homogeneous coordinates are determined up to a common left factor. -/
theorem coords_ofCoords {n : ℕ} (g : Fin (n + 1) → G) (i : Fin (n + 1)) :
    coords (ofCoords g) i = (g 0)⁻¹ * g i := by
  change ((g i)⁻¹ * g 0)⁻¹ = _
  group

/-- The point of the realisation given by a simplex of the nerve and barycentric coordinates. -/
def nervePoint {n : ℕ} (σ : (nerve (SingleObj G)) _⦋n⦌) (p : stdSimplex ℝ (Fin (n + 1))) :
    SSet.toTop.obj (nerve (SingleObj G)) :=
  (SSet.toTop.map (SSet.yonedaEquiv.symm σ)).hom ((SimplexCategory.toTopHomeo ⦋n⦌).symm p)

/-- The points of simplices respect the simplicial operators. -/
theorem nervePoint_map {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (σ : (nerve (SingleObj G)) _⦋n⦌)
    (p : stdSimplex ℝ (Fin (m + 1))) :
    nervePoint ((nerve (SingleObj G)).map θ.op σ) p = nervePoint σ (stdSimplex.map θ p) := by
  have h : SSet.stdSimplex.map θ ≫ SSet.yonedaEquiv.symm σ =
      SSet.yonedaEquiv.symm ((nerve (SingleObj G)).map θ.op σ) := by
    exact SSet.yonedaEquiv_symm_naturality_left θ σ
  rw [nervePoint, ← h, Functor.map_comp]
  exact congrArg (SSet.toTop.map (SSet.yonedaEquiv.symm σ)).hom
    (SimplexCategory.toTopHomeo_symm_naturality_apply θ p).symm

/-- The point of the realisation of the nerve at a point of the universal space. -/
def ofUniversalSpace : UniversalSpace G → SSet.toTop.obj (nerve (SingleObj G)) :=
  Quot.lift (fun a => nervePoint (ofCoords a.2.1) a.2.2) (by
    rintro _ _ ⟨m, n, θ, g, x, rfl, rfl⟩
    exact nervePoint_map (SimplexCategory.Hom.mk θ) (ofCoords g) x)

/-- It only depends on the orbit. -/
theorem ofUniversalSpace_smul (a : G) (x : UniversalSpace G) :
    ofUniversalSpace (a • x) = ofUniversalSpace x := by
  induction x using Quot.ind with | _ c => ?_
  refine congrArg (fun σ => nervePoint σ c.2.2) ?_
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j f => heq_of_eq ?_
  change (a * c.2.1 j)⁻¹ * (a * c.2.1 i) = (c.2.1 j)⁻¹ * c.2.1 i
  group

variable [TopologicalSpace G] [DiscreteTopology G]

/-- It is continuous. -/
theorem continuous_ofUniversalSpace : Continuous (ofUniversalSpace (G := G)) := by
  refine continuous_coinduced_dom.2 (continuous_le_dom TopologicalSpace.compactlyGenerated_le_self ?_)
  refine continuous_sigma fun n => continuous_prod_of_discrete_left.2 fun g => ?_
  let σ : (nerve (SingleObj G)) _⦋n⦌ := ofCoords g
  exact (SSet.toTop.map (SSet.yonedaEquiv.symm σ)).hom.continuous.comp
    (SimplexCategory.toTopHomeo ⦋n⦌).symm.continuous

variable (G) in
/-- The singular simplices of the orbit space given by the simplices of the nerve. -/
def toOrbit : nerve (SingleObj G) ⟶ TopCat.toSSet.obj (ClassifyingSpace G) where
  app m := TypeCat.ofHom fun σ => ((ClassifyingSpace G).toSSetObjEquiv m).symm
    ((ClassifyingSpace.proj G).comp (UniversalSpace.simplex (coords σ)))
  naturality m l f := by
    ext σ
    apply ((ClassifyingSpace G).toSSetObjEquiv l).injective
    refine ContinuousMap.ext fun p => ?_
    change ClassifyingSpace.proj G (UniversalSpace.simplex
        (coords ((nerve (SingleObj G)).map f σ)) p) =
      ClassifyingSpace.proj G (UniversalSpace.simplex (coords σ) (stdSimplex.map f.unop p))
    let θ := f.unop.toOrderHom
    have h₁ : UniversalSpace.simplex (coords σ ∘ θ) p =
        UniversalSpace.simplex (coords σ) (stdSimplex.map f.unop p) :=
      Quot.sound ⟨_, _, θ, coords σ, p, rfl, rfl⟩
    rw [← h₁]
    refine Quotient.sound ⟨(coords σ (θ 0))⁻¹, ?_⟩
    refine congrArg (fun g => UniversalSpace.simplex g p) (funext fun i => ?_)
    change (coords σ (θ 0))⁻¹ * coords σ (θ i) =
      (show G from σ.map (homOfLE (θ.monotone (Fin.zero_le i))))⁻¹
    simp only [coords, inv_inv]
    rw [nerve_map_mul σ (Fin.zero_le (θ 0)) (θ.monotone (Fin.zero_le i)), mul_inv_rev,
      mul_inv_cancel_left]

/-- **For a discrete group the nerve gives the orbit space of the universal space.** -/
theorem nonempty_homeomorph_classifyingSpace :
    Nonempty ((AlgebraicTopology.nerveClassifyingSpace G).right ≃ₜ ClassifyingSpace G) := by
  let X : SSet.{u} := nerve (SingleObj G)
  let F := (sSetTopAdj.homEquiv X (ClassifyingSpace G)).symm (toOrbit G)
  have key : ∀ (n : ℕ) (σ : X _⦋n⦌) (p : stdSimplex ℝ (Fin (n + 1))),
      F (nervePoint σ p) = ClassifyingSpace.proj G (UniversalSpace.simplex (coords σ) p) := by
    intro n σ p
    have e : ((toOrbit G).app (op ⦋n⦌) σ).down =
        ((sSetTopAdj.unit.app X).app (op ⦋n⦌) σ).down ≫ F := by
      conv_lhs => rw [show toOrbit G = sSetTopAdj.unit.app X ≫ TopCat.toSSet.map F from
        ((sSetTopAdj.homEquiv X (ClassifyingSpace G)).apply_symm_apply (toOrbit G)).symm.trans
          (sSetTopAdj.homEquiv_unit _ _ _)]
      rfl
    rw [sSetTopAdj_unit_app_app_down] at e
    exact (ConcreteCategory.congr_hom e (ULift.up p)).symm
  let B : ClassifyingSpace G → SSet.toTop.obj X :=
    Quotient.lift ofUniversalSpace (by
      rintro a b ⟨g, rfl⟩
      exact ofUniversalSpace_smul g b)
  have hB : Continuous B := continuous_quot_lift _ continuous_ofUniversalSpace
  have left : ∀ x, B (F x) = x := by
    have e : F ≫ TopCat.ofHom ⟨B, hB⟩ = 𝟙 _ := by
      apply (sSetTopAdj.homEquiv X (SSet.toTop.obj X)).injective
      ext m σ
      obtain ⟨m⟩ := m
      apply ((SSet.toTop.obj X).toSSetObjEquiv (op m)).injective
      refine ContinuousMap.ext fun p => ?_
      rw [sSetTopAdj.homEquiv_unit, sSetTopAdj.homEquiv_unit]
      have h : ∀ (φ : SSet.toTop.obj X ⟶ SSet.toTop.obj X),
          (SSet.toTop.obj X).toSSetObjEquiv (op m)
            ((sSetTopAdj.unit.app X ≫ TopCat.toSSet.map φ).app (op m) σ) p =
          φ (nervePoint (n := m.len) σ p) := by
        intro φ
        change φ ((ConcreteCategory.hom ((sSetTopAdj.unit.app X).app (op m) σ).down) (ULift.up p)) = _
        rw [sSetTopAdj_unit_app_app_down]
        rfl
      refine (h _).trans (Eq.trans ?_ (h _).symm)
      change B (F (nervePoint (n := m.len) σ p)) = nervePoint (n := m.len) σ p
      rw [key]
      exact congrArg (fun s => nervePoint (n := m.len) s p) (ofCoords_coords σ)
    exact fun x => ConcreteCategory.congr_hom e x
  have right : ∀ y, F (B y) = y := by
    intro y
    induction y using Quotient.ind with | _ x => ?_
    induction x using Quot.ind with | _ c => ?_
    refine (key c.1 (ofCoords c.2.1) c.2.2).trans (Quotient.sound ⟨(c.2.1 0)⁻¹, ?_⟩)
    refine congrArg (fun g => UniversalSpace.simplex g c.2.2) (funext fun i => ?_)
    exact (coords_ofCoords c.2.1 i).symm
  exact ⟨{ toFun := F, invFun := B, left_inv := left, right_inv := right
           continuous_toFun := F.hom.continuous, continuous_invFun := hB }⟩

end Orbit

end BasedRealizationSanity

end
