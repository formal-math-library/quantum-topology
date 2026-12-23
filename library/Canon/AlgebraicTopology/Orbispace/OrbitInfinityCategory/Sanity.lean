import Canon.AlgebraicTopology.Orbispace.OrbitInfinityCategory
import Canon.InfinityCat.CoherentNerve
import Canon.Lemmas.InfinityCat.CoherentQuasicategory
import Canon.Lemmas.InfinityCat.SingularKan
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

universe u

section

open CategoryTheory Topology Simplicial MonoidalCategory

namespace ContAction

/-- The singular simplices of a subsingleton space are unique. -/
theorem subsingleton_toSSet_obj (T : TopCat.{u}) [Subsingleton T] (n : SimplexCategoryᵒᵖ) :
    Subsingleton ((TopCat.toSSet.obj T).obj n) :=
  haveI : Subsingleton C(stdSimplex ℝ (Fin (n.unop.len + 1)), T) :=
    ⟨fun _ _ => ContinuousMap.ext fun _ => Subsingleton.elim _ _⟩
  (TopCat.toSSetObjEquiv T n).subsingleton

/-- Two maps into a simplicial set with at most one simplex in each degree agree. -/
theorem sSet_hom_eq_of_subsingleton {A S : SSet.{u}} (h : ∀ n, Subsingleton (S.obj n))
    (f g : A ⟶ S) : f = g := by
  ext n x
  exact (h n).elim _ _

/-- The coherent nerve of a `TopCat`-enriched category with one object whose hom-spaces are
subsingletons, one of them inhabited, has exactly one vertex. -/
theorem card_topCoherentNerve_zero_eq_one (C : Type u) [EnrichedCategory TopCat.{u} C]
    (hC : ∀ X Y : C, X = Y)
    (hHom : ∀ X Y : C, Subsingleton (EnrichedCategory.Hom (V := TopCat.{u}) X Y))
    (x₀ : C) (p₀ : EnrichedCategory.Hom (V := TopCat.{u}) x₀ x₀) :
    Nat.card ((topCoherentNerve C) _⦋0⦌) = 1 := by
  have key : ∀ (A : SSet.{u}) (X Y : C)
      (f g : A ⟶ TopCat.toSSet.obj (EnrichedCategory.Hom (V := TopCat.{u}) X Y)), f = g :=
    fun _ X Y f g =>
      sSet_hom_eq_of_subsingleton (fun n => @subsingleton_toSSet_obj _ (hHom X Y) n) f g
  refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun σ τ => ?_⟩, ⟨?_⟩⟩
  · exact EnrichedFunctor.ext _ (fun _ => hC _ _) fun X Y => key _ (τ.obj X) (τ.obj Y) _ _
  · exact
      { obj := fun _ => x₀
        map := fun _ _ => SSet.const (TopCat.toSSetObj₀Equiv.symm p₀)
        map_id := fun _ => key _ x₀ x₀ _ _
        map_comp := fun _ _ _ => key _ x₀ x₀ _ _ }

/-- The closed subgroups of the trivial group coincide. -/
theorem closedSubgroup_punit_eq (H K : ClosedSubgroup PUnit.{1}) : H = K :=
  SetLike.ext fun x => by
    rw [Subsingleton.elim x 1]
    exact iff_of_true (one_mem H) (one_mem K)

/-- The weight `t ↦ ∑ₖ tₖ w(xₖ)` of a chain `x` on the topological simplex. -/
noncomputable def chainWeight {P : Type*} [Category P] (w : P → ℝ) {n : ℕ}
    (x : ComposableArrows P n) : C(stdSimplex ℝ (Fin (n + 1)), ℝ) :=
  ⟨fun t => ∑ k, t k * w (x.obj k),
    continuous_finsetSum _ fun k _ =>
      ((continuous_apply k).comp continuous_subtype_val).mul continuous_const⟩

/-- Reindexing a chain along `θ` and pushing the simplex forward along `θ` give the same
weight. -/
theorem chainWeight_map {P : Type*} [Category P] (w : P → ℝ) {m n : ℕ}
    (x : ComposableArrows P n) (θ : Fin (m + 1) →o Fin (n + 1))
    (t : stdSimplex ℝ (Fin (m + 1))) :
    chainWeight w (x.whiskerLeft θ.monotone.functor) t = chainWeight w x (stdSimplex.map θ t) := by
  classical
  change ∑ l, t l * w (x.obj (θ l)) = ∑ k, (stdSimplex.map θ t) k * w (x.obj k)
  simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_mul]
  refine (Finset.sum_fiberwise Finset.univ θ _).symm.trans (Finset.sum_congr rfl fun k _ => ?_)
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [(Finset.mem_filter.1 hl).2]

/-- The map `N(P) → Sing X` sending a chain `x` to `φ ∘ (t ↦ ∑ₖ tₖ w(xₖ))`. -/
noncomputable def weightSing {P : Type u} [Category.{u} P] (X : TopCat.{u}) (φ : C(ℝ, X))
    (w : P → ℝ) : nerve P ⟶ TopCat.toSSet.obj X where
  app n := TypeCat.ofHom fun x => (X.toSSetObjEquiv n).symm (φ.comp (chainWeight w x))
  naturality n m θ := by
    ext x
    apply (X.toSSetObjEquiv m).injective
    ext t
    exact congrArg φ (chainWeight_map w x θ.unop.toOrderHom t)

/-- An `n`-simplex of `Sing(X × Y)` built by `μ` from two `n`-simplices is their pairing. -/
theorem toSSetObjEquiv_μ_apply (X Y : TopCat.{u}) (n : SimplexCategoryᵒᵖ)
    (A : (TopCat.toSSet.obj X).obj n) (B : (TopCat.toSSet.obj Y).obj n)
    (t : stdSimplex ℝ (Fin (n.unop.len + 1))) :
    TopCat.toSSetObjEquiv (X ⊗ Y) n ((Functor.LaxMonoidal.μ TopCat.toSSet X Y).app n (A, B)) t =
      ((TopCat.toSSetObjEquiv X n A t, TopCat.toSSetObjEquiv Y n B t) : X × Y) :=
  Prod.ext (congrArg (fun f : TopCat.toSSet.obj X ⊗ TopCat.toSSet.obj Y ⟶ TopCat.toSSet.obj X =>
      TopCat.toSSetObjEquiv X n (f.app n (A, B)) t) (Functor.Monoidal.μ_fst TopCat.toSSet X Y))
    (congrArg (fun f : TopCat.toSSet.obj X ⊗ TopCat.toSSet.obj Y ⟶ TopCat.toSSet.obj Y =>
      TopCat.toSSetObjEquiv Y n (f.app n (A, B)) t) (Functor.Monoidal.μ_snd TopCat.toSSet X Y))

/-- The simplex of the coherent nerve given by a weight `w` on the paths of the thickening, additive
under composition, and a one-parameter family `φ` of endomorphisms of `x`, additive under
composition: every vertex goes to `x`, a chain of paths `x₀ ⊆ … ⊆ xₙ` to `t ↦ φ(∑ₖ tₖ w(xₖ))`. -/
noncomputable def simplexOfWeight {J : Type u} [LinearOrder J] {C : Type u}
    [EnrichedCategory TopCat.{u} C] (x : C)
    (φ : C(ℝ, EnrichedCategory.Hom (V := TopCat.{u}) x x))
    (hφ0 : ∀ z, eId TopCat.{u} x z = φ 0)
    (hφadd : ∀ a b, eComp TopCat.{u} x x x (φ a, φ b) = φ (a + b))
    (w : ∀ {i j : SimplicialThickening J}, (i ⟶ j) → ℝ) (hw0 : ∀ i, w (𝟙 i) = 0)
    (hwc : ∀ {i j k : SimplicialThickening J} (p : i ⟶ j) (q : j ⟶ k), w (p ≫ q) = w p + w q) :
    EnrichedFunctor SSet.{u} (SimplicialThickening J)
      (ForgetEnrichment SSet.{u} (TransportEnrichment TopCat.toSSet.{u} C)) where
  obj _ := x
  map i j := weightSing _ φ (w (i := i) (j := j))
  map_id i := by
    ext n z
    apply (TopCat.toSSetObjEquiv _ n).injective
    ext t
    change φ (∑ k, t k * w (𝟙 i)) = eId TopCat.{u} x
      (TopCat.toSSetObjEquiv _ n ((Functor.LaxMonoidal.ε TopCat.toSSet.{u}).app n z) t)
    simp only [hw0, mul_zero, Finset.sum_const_zero, hφ0]
  map_comp i j k := by
    ext n ⟨a, b⟩
    apply (TopCat.toSSetObjEquiv _ n).injective
    ext t
    change φ (∑ k, t k * w (a.obj k ≫ b.obj k)) = eComp TopCat.{u} x x x
      (TopCat.toSSetObjEquiv _ n ((Functor.LaxMonoidal.μ TopCat.toSSet.{u} _ _).app n
        ((weightSing _ φ w).app n a, (weightSing _ φ w).app n b)) t)
    rw [toSSetObjEquiv_μ_apply]
    change _ = eComp TopCat.{u} x x x (φ (∑ k, t k * w (a.obj k)), φ (∑ k, t k * w (b.obj k)))
    simp only [hφadd, hwc, mul_add, Finset.sum_add_distrib]

/-- A path of the thickening of `[2]` skips the middle vertex: it runs from `0` to `2` and
avoids `1`. -/
def SkipsMiddle {i j : SimplicialThickening (ULift.{u} (Fin 3))} (p : i ⟶ j) : Prop :=
  (⟨1⟩ : ULift.{u} (Fin 3)) ∉ p.I ∧ i.as.down.val < 1 ∧ 1 < j.as.down.val

/-- A composite skips the middle vertex iff exactly one factor does. -/
theorem skipsMiddle_comp {i j k : SimplicialThickening (ULift.{u} (Fin 3))} (p : i ⟶ j)
    (q : j ⟶ k) :
    (SkipsMiddle (p ≫ q) ↔ SkipsMiddle p ∨ SkipsMiddle q) ∧ ¬(SkipsMiddle p ∧ SkipsMiddle q) := by
  have hpl : ∀ x ∈ p.I, i.as.down.val ≤ x.down.val := fun x hx => p.left_le x hx
  have hpr : ∀ x ∈ p.I, x.down.val ≤ j.as.down.val := fun x hx => p.le_right x hx
  have hql : ∀ x ∈ q.I, j.as.down.val ≤ x.down.val := fun x hx => q.left_le x hx
  have hqr : ∀ x ∈ q.I, x.down.val ≤ k.as.down.val := fun x hx => q.le_right x hx
  have hjp : j.as ∈ p.I := p.right
  have hjq : j.as ∈ q.I := q.left
  have hk := k.as.down.isLt
  have hj := j.as.down.isLt
  have h1 : ∀ x : ULift.{u} (Fin 3), x.down.val = 1 → x = ⟨1⟩ := fun x hx =>
    ULift.ext _ _ (Fin.ext hx)
  have hI : (p ≫ q).I = p.I ∪ q.I := rfl
  unfold SkipsMiddle
  rw [hI, Set.mem_union]
  refine ⟨⟨fun ⟨hn, ha, hc⟩ => ?_, ?_⟩, ?_⟩
  · replace hn := not_or.1 hn
    have hb1 : j.as.down.val ≠ 1 := fun h => hn.1 (h1 _ h ▸ hjp)
    rcases Nat.lt_or_gt_of_ne hb1 with hb | hb
    · exact Or.inr ⟨hn.2, hb, hc⟩
    · exact Or.inl ⟨hn.1, ha, hb⟩
  · rintro (⟨hn, ha, hb⟩ | ⟨hn, ha, hb⟩)
    · refine ⟨not_or.2 ⟨hn, fun h => ?_⟩, ha, ?_⟩
      · have := hql _ h; simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.one_mod] at this; omega
      · have := hql _ q.right; omega
    · refine ⟨not_or.2 ⟨fun h => ?_, hn⟩, ?_, hb⟩
      · have := hpr _ h; simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.one_mod] at this; omega
      · have := hpr _ p.left; omega
  · rintro ⟨⟨_, _, hb⟩, ⟨_, hb', _⟩⟩
    omega

open Classical in
/-- The weight of a path of the thickening of `[2]`: `1` if it skips the middle vertex, else `0`. -/
noncomputable def skipWeight {i j : SimplicialThickening (ULift.{u} (Fin 3))} (p : i ⟶ j) : ℝ :=
  if SkipsMiddle p then 1 else 0

/-- Identity paths do not skip the middle vertex. -/
theorem skipWeight_id (i : SimplicialThickening (ULift.{u} (Fin 3))) : skipWeight (𝟙 i) = 0 :=
  if_neg fun ⟨_, h1, h2⟩ => by omega

/-- The skip weight is additive under composition of paths. -/
theorem skipWeight_comp {i j k : SimplicialThickening (ULift.{u} (Fin 3))} (p : i ⟶ j)
    (q : j ⟶ k) : skipWeight (p ≫ q) = skipWeight p + skipWeight q := by
  obtain ⟨h, hn⟩ := skipsMiddle_comp p q
  unfold skipWeight
  by_cases hp : SkipsMiddle p <;> by_cases hq : SkipsMiddle q
  · exact absurd ⟨hp, hq⟩ hn
  · rw [if_pos (h.2 (Or.inl hp)), if_pos hp, if_neg hq, add_zero]
  · rw [if_pos (h.2 (Or.inr hq)), if_neg hp, if_pos hq, zero_add]
  · rw [if_neg fun h' => (h.1 h').elim hp hq, if_neg hp, if_neg hq, add_zero]

/-- The skip weight is `0` or `1`. -/
theorem skipWeight_eq_zero_or_one {i j : SimplicialThickening (ULift.{u} (Fin 3))} (p : i ⟶ j) :
    skipWeight p = 0 ∨ skipWeight p = 1 := by
  unfold skipWeight; split_ifs <;> simp only [one_ne_zero, or_true, zero_ne_one, or_false]

/-- The thickening of `[1]` has at most one path between two vertices. -/
theorem path_fin_two_eq {i j : SimplicialThickening (ULift.{u} (Fin 2))} (p q : i ⟶ j) :
    p = q := by
  ext t
  have key : ∀ r : i ⟶ j, t ∈ r.I ↔ t = i.as ∨ t = j.as := fun r =>
    ⟨fun ht => by
      have h1 : i.as.down.val ≤ t.down.val := r.left_le t ht
      have h2 : t.down.val ≤ j.as.down.val := r.le_right t ht
      have h3 := j.as.down.isLt
      simp only [ULift.ext_iff, Fin.ext_iff]
      omega,
    by rintro (rfl | rfl); exacts [r.left, r.right]⟩
  rw [key p, key q]

/-- The path `{0, 2}` of the thickening of `[2]`, skipping the middle vertex. -/
def skipPath : (⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin 3))) ⟶ ⟨⟨2⟩⟩ where
  I := {⟨0⟩, ⟨2⟩}
  left := Or.inl rfl
  right := Or.inr rfl
  left_le k _ := Fin.zero_le k.down
  le_right k hk := by rcases hk with rfl | rfl <;> decide

/-- The `1`-simplex `{0, 2} ⊆ {0, 1, 2}` of the hom-complex `0 → 2` of the thickening of `[2]`. -/
def skipChain : ((⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin 3))) ⟶[SSet.{u}] ⟨⟨2⟩⟩) _⦋1⦌ :=
  ComposableArrows.mk₁ (C := (⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin 3))) ⟶ ⟨⟨2⟩⟩)
    (⟨⟨⟨fun k hk => ⟨Fin.zero_le k.down, by rcases hk with rfl | rfl <;> decide⟩⟩⟩⟩ :
      skipPath ⟶ LocallyDiscreteTop.fullHom (⟨0⟩ : ULift.{u} (Fin 3)) ⟨2⟩ (by decide))

/-- The barycentre of the topological `1`-simplex. -/
noncomputable def midpoint₁ : stdSimplex ℝ (Fin 2) :=
  ⟨fun _ => 1 / 2, fun _ => by norm_num, by
    simp only [one_div, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, mul_inv_cancel₀]⟩

/-- The one-parameter subgroup `s ↦ exp(2πis)` of the circle, a loop at `1` on `[0, 1]`. -/
noncomputable def circleLoop : C(ℝ, Circle) :=
  Circle.exp.comp ⟨fun s => 2 * Real.pi * s, by fun_prop⟩

/-- The circle loop starts at `1`. -/
theorem circleLoop_zero : circleLoop 0 = 1 := by
  simp only [circleLoop, ContinuousMap.comp_apply, ContinuousMap.coe_mk, mul_zero, Circle.exp_zero]

/-- The circle loop is a one-parameter subgroup. -/
theorem circleLoop_add (a b : ℝ) : circleLoop (a + b) = circleLoop a * circleLoop b := by
  simp only [circleLoop, ContinuousMap.comp_apply, ContinuousMap.coe_mk, mul_add, Circle.exp_add]

/-- The circle loop closes up at `s = 1`. -/
theorem circleLoop_one : circleLoop 1 = 1 := by
  simp only [circleLoop, ContinuousMap.comp_apply, ContinuousMap.coe_mk, mul_one, Circle.exp_two_pi]

/-- Halfway round, the circle loop is at `-1 ≠ 1`. -/
theorem circleLoop_half_ne_one : circleLoop (1 / 2) ≠ 1 := by
  intro h
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h
  have h1 : (1 : ℝ) * Real.pi = (2 * n) * Real.pi := by
    change 2 * Real.pi * (1 / 2) = _ at hn; linarith
  have h2 : ((1 : ℤ) : ℝ) = ((2 * n : ℤ) : ℝ) := by
    push_cast; exact mul_right_cancel₀ Real.pi_ne_zero h1
  have := Int.cast_injective h2
  omega

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G]

omit [CompactSpace G] [T2Space G] in
/-- A morphism of `OrbitTopCat G` is determined by its underlying continuous map. -/
theorem hom_ext_of_continuousMap {H K : OrbitTopCat G} {φ ψ : H ⟶ K}
    (h : φ.hom.hom.hom.hom = ψ.hom.hom.hom.hom) : φ = ψ := by
  apply InducedCategory.hom_ext; apply ObjectProperty.hom_ext; apply Action.Hom.ext
  ext x
  exact DFunLike.congr_fun h x

/-- The free orbit `G/e` as an object of `OrbitTopCat G`. -/
abbrev freeObj : OrbitTopCat G := freeOrbit

/-- The orbit `G/G = ∗` as an object of `OrbitTopCat G`. -/
abbrev topObj : OrbitTopCat G :=
  (⟨⊤, by change IsClosed ((⊤ : Subgroup G) : Set G); rw [Subgroup.coe_top]; exact isClosed_univ⟩ :
    ClosedSubgroup G)

/-- The right translation `r_g : xe ↦ xge` as a point of the hom-space `Map_G(G/e, G/e)`. -/
noncomputable def rightTranslateHom (g : G) :
    EnrichedCategory.Hom (V := TopCat.{u}) (freeObj (G := G)) freeObj :=
  orbitRightTranslate g

/-- The value `φ(e)` of a `G`-map `φ : G/e → G/e` at the base coset. -/
noncomputable def evalBase (φ : freeObj (G := G) ⟶ freeObj) : G ⧸ (⊥ : Subgroup G) :=
  Prod.fst (α := G ⧸ (⊥ : Subgroup G)) (β := PUnit.{u + 1})
    (φ.hom.hom.hom.hom ((QuotientGroup.mk 1 : G ⧸ (⊥ : Subgroup G)), PUnit.unit))

/-- The hom-space `Map_G(G/e, G/e)` is homeomorphic to `G` by right translation `g ↦ r_g`. -/
theorem isHomeomorph_rightTranslateHom : IsHomeomorph (rightTranslateHom (G := G)) := by
  have : IsClosed ((⊥ : Subgroup G) : Set G) := by
    rw [Subgroup.coe_bot]; exact isClosed_singleton
  have : T2Space (orbit G (freeObj (G := G))).obj.V :=
    inferInstanceAs (T2Space ((G ⧸ (⊥ : Subgroup G)) × PUnit.{u + 1}))
  have : T2Space (EnrichedCategory.Hom (V := TopCat.{u}) (freeObj (G := G)) freeObj) :=
    Topology.IsEmbedding.t2Space (f := fun φ : freeObj (G := G) ⟶ freeObj => φ.hom.hom.hom.hom)
      ⟨⟨rfl⟩, fun _ _ => hom_ext_of_continuousMap⟩
  rw [isHomeomorph_iff_continuous_bijective]
  refine ⟨?_, ⟨fun g g' h => ?_, fun (φ : freeObj (G := G) ⟶ freeObj) => ?_⟩⟩
  · have hq : IsOpenQuotientMap (Prod.map (id : G → G)
        (Prod.map (QuotientGroup.mk : G → G ⧸ (⊥ : Subgroup G)) (id : PUnit.{u + 1} → PUnit))) :=
      IsOpenQuotientMap.id.prodMap (QuotientGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id)
    have hF : Continuous fun q : G × ((G ⧸ (⊥ : Subgroup G)) × PUnit.{u + 1}) =>
        (rightTranslate q.1 q.2.1, q.2.2) :=
      hq.continuous_comp_iff.1 (Continuous.congr
        ((QuotientGroup.continuous_mk.comp (continuous_snd.fst.mul continuous_fst)).prodMk
          continuous_snd.snd) fun _ => rfl)
    exact continuous_induced_rng.2 ((ContinuousMap.curry ⟨_, hF⟩).continuous.congr fun _ => rfl)
  · have h1 : (QuotientGroup.mk (1 * g) : G ⧸ (⊥ : Subgroup G)) = QuotientGroup.mk (1 * g') :=
      congrArg evalBase h
    rw [QuotientGroup.eq, Subgroup.mem_bot, inv_mul_eq_one] at h1
    simpa only [one_mul] using h1
  · obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (evalBase φ)
    refine ⟨g, hom_ext_of_continuousMap ?_⟩
    ext ⟨x, p⟩
    induction x using QuotientGroup.induction_on with | H x => ?_
    have hc := congrArg (fun f : (orbit G (freeObj (G := G))).obj.V ⟶ (orbit G freeObj).obj.V =>
      f.hom ((QuotientGroup.mk 1 : G ⧸ (⊥ : Subgroup G)), PUnit.unit)) (φ.hom.hom.comm x)
    change φ.hom.hom.hom.hom ((QuotientGroup.mk (x * 1) : G ⧸ (⊥ : Subgroup G)), PUnit.unit) =
      (x • evalBase φ, Prod.snd (α := G ⧸ (⊥ : Subgroup G)) (β := PUnit.{u + 1})
        (φ.hom.hom.hom.hom ((QuotientGroup.mk 1 : G ⧸ (⊥ : Subgroup G)), PUnit.unit))) at hc
    rw [mul_one] at hc
    obtain rfl : p = PUnit.unit := Subsingleton.elim _ _
    exact Eq.trans (Prod.ext (congrArg (x • ·) hg) (Subsingleton.elim _ _)) hc.symm

omit [T2Space G] in
/-- For every closed `H`, the hom-space `Map_G(G/H, G/G)` is a point. -/
theorem hom_topObj_subsingleton_nonempty (H : OrbitTopCat G) :
    Subsingleton (EnrichedCategory.Hom (V := TopCat.{u}) H topObj) ∧
      Nonempty (EnrichedCategory.Hom (V := TopCat.{u}) H topObj) := by
  have : Subsingleton (G ⧸ (⊤ : Subgroup G)) := QuotientGroup.subsingleton_quotient_top
  have : Subsingleton (orbit G (topObj (G := G))).obj.V :=
    inferInstanceAs (Subsingleton ((G ⧸ (⊤ : Subgroup G)) × PUnit.{u + 1}))
  refine ⟨⟨fun φ ψ => hom_ext_of_continuousMap
    (ContinuousMap.ext fun _ => Subsingleton.elim _ _)⟩, ⟨?_⟩⟩
  exact InducedCategory.homMk (ObjectProperty.homMk (X := orbit G H) (Y := orbit G topObj)
    ⟨TopCat.ofHom (ContinuousMap.const _ ((QuotientGroup.mk 1 : G ⧸ (⊤ : Subgroup G)), PUnit.unit)),
      fun _ => TopCat.ext fun _ => Subsingleton.elim _ _⟩)

/-- For the trivial group, the orbit ∞-category has exactly one vertex. -/
theorem card_orbitInfinityCategory_punit_zero :
    Nat.card ((orbitInfinityCategory PUnit.{1}) _⦋0⦌) = 1 :=
  card_topCoherentNerve_zero_eq_one _ closedSubgroup_punit_eq
    (fun X Y => ⟨fun φ ψ => by
      have : Subsingleton (PUnit.{1} ⧸ ClosedSubgroup.toSubgroup (Y : ClosedSubgroup PUnit.{1})) :=
        QuotientGroup.mk_surjective.subsingleton
      have : Subsingleton (orbit PUnit.{1} Y).obj.V :=
        inferInstanceAs (Subsingleton
          ((PUnit ⧸ ClosedSubgroup.toSubgroup (Y : ClosedSubgroup PUnit.{1})) × PUnit.{1}))
      apply InducedCategory.hom_ext; apply ObjectProperty.hom_ext; apply Action.Hom.ext
      ext x
      exact Subsingleton.elim _ _⟩)
    freeOrbit (𝟙 _)

/-- `r_1` is the identity of `G/e`. -/
theorem rightTranslateHom_one : rightTranslateHom (1 : G) = 𝟙 (freeObj (G := G)) := by
  apply hom_ext_of_continuousMap
  ext ⟨x, _⟩
  induction x using QuotientGroup.induction_on
  exact Prod.ext (congrArg QuotientGroup.mk (mul_one _)) rfl

/-- `r_{gh} = r_g ≫ r_h`. -/
theorem rightTranslateHom_mul (g h : G) :
    rightTranslateHom (g * h) = (rightTranslateHom g ≫ rightTranslateHom h :
      freeObj (G := G) ⟶ freeObj) := by
  apply hom_ext_of_continuousMap
  ext ⟨x, _⟩
  induction x using QuotientGroup.induction_on
  exact Prod.ext (congrArg QuotientGroup.mk (mul_assoc _ g h).symm) rfl

/-- The simplicial functor from the thickening of `[2]` to `Sing` of the topological category
`OrbitTopCat G` (a 2-simplex of `Orb_G`) at `G/e, G/e, G/e` with identity edges whose long edge
carries the path `s ↦ r_{ψ(s)}` for a one-parameter subgroup `ψ : ℝ → G`. -/
noncomputable def skipSimplex (ψ : C(ℝ, G)) (hψ0 : ψ 0 = 1)
    (hψ : ∀ a b, ψ (a + b) = ψ a * ψ b) :
    EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 3)))
      (ForgetEnrichment SSet.{u} (TransportEnrichment TopCat.toSSet.{u} (OrbitTopCat G))) :=
  simplexOfWeight (C := OrbitTopCat G) freeObj
    ((⟨rightTranslateHom, isHomeomorph_rightTranslateHom.continuous⟩ :
      C(G, EnrichedCategory.Hom (V := TopCat.{u}) (freeObj (G := G)) freeObj)).comp ψ)
    (fun _ => by
      change 𝟙 _ = rightTranslateHom (ψ 0)
      rw [hψ0, rightTranslateHom_one])
    (fun a b => by
      change rightTranslateHom (ψ a) ≫ rightTranslateHom (ψ b) = rightTranslateHom (ψ (a + b))
      rw [hψ, rightTranslateHom_mul])
    skipWeight skipWeight_id skipWeight_comp

/-- Two skip simplices whose subgroups agree at `1` have the same image under every
`θ : [1] → [2]`; in particular the same three faces. -/
theorem skipSimplex_map_eq (ψ ψ' : C(ℝ, G)) (hψ0 : ψ 0 = 1) (hψ'0 : ψ' 0 = 1)
    (hψ : ∀ a b, ψ (a + b) = ψ a * ψ b) (hψ' : ∀ a b, ψ' (a + b) = ψ' a * ψ' b)
    (h1 : ψ 1 = ψ' 1) (θ : ⦋1⦌ ⟶ ⦋2⦌) :
    (orbitInfinityCategory G).map θ.op (skipSimplex ψ hψ0 hψ) =
      (orbitInfinityCategory G).map θ.op (skipSimplex ψ' hψ'0 hψ') := by
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun X Y => (Category.comp_id _).trans ?_
  ext n x
  apply (TopCat.toSSetObjEquiv _ n).injective
  ext t
  have hx : ∀ k, x.obj k = x.obj 0 := fun k => path_fin_two_eq _ _
  let F := SimplicialThickening.functorMap θ.toOrderHom.uliftMap X Y
  change rightTranslateHom (ψ (∑ k, t k * skipWeight (F.obj (x.obj k)))) =
    rightTranslateHom (ψ' (∑ k, t k * skipWeight (F.obj (x.obj k))))
  simp only [hx, ← Finset.sum_mul, stdSimplex.sum_eq_one, one_mul]
  rcases skipWeight_eq_zero_or_one (F.obj (x.obj 0)) with h | h <;> rw [h]
  · rw [hψ0, hψ'0]
  · rw [h1]

/-- Skip simplices whose subgroups differ at `1/2` are different. -/
theorem skipSimplex_ne (ψ ψ' : C(ℝ, G)) (hψ0 : ψ 0 = 1) (hψ'0 : ψ' 0 = 1)
    (hψ : ∀ a b, ψ (a + b) = ψ a * ψ b) (hψ' : ∀ a b, ψ' (a + b) = ψ' a * ψ' b)
    (hne : ψ (1 / 2) ≠ ψ' (1 / 2)) :
    skipSimplex ψ hψ0 hψ ≠ skipSimplex ψ' hψ'0 hψ' := by
  intro h
  have key : ∀ F : (orbitInfinityCategory G) _⦋2⦌, skipSimplex ψ hψ0 hψ = F →
      HEq ((F.map ⟨⟨0⟩⟩ ⟨⟨2⟩⟩).app (Opposite.op ⦋1⦌) skipChain)
        (((skipSimplex ψ hψ0 hψ).map ⟨⟨0⟩⟩ ⟨⟨2⟩⟩).app (Opposite.op ⦋1⦌) skipChain) := by
    rintro F rfl; rfl
  have h' := (eq_of_heq (key (skipSimplex ψ' hψ'0 hψ') h)).symm
  have h'' := congrArg (fun s => TopCat.toSSetObjEquiv _ _ s midpoint₁) h'
  have w0 : skipWeight (skipPath.{u}) = 1 := if_pos ⟨fun hk => by
    rcases hk with h | h <;> exact absurd (congrArg (fun x => x.down.val) h) (by decide),
    by decide, by decide⟩
  have w1 : skipWeight (LocallyDiscreteTop.fullHom (⟨0⟩ : ULift.{u} (Fin 3)) ⟨2⟩ (by decide)) = 0 :=
    if_neg fun hs => hs.1 ⟨by decide, by decide⟩
  change rightTranslateHom (ψ (∑ k : Fin 2, midpoint₁ k * skipWeight (skipChain.obj k))) =
    rightTranslateHom (ψ' (∑ k : Fin 2, midpoint₁ k * skipWeight (skipChain.obj k))) at h''
  have hs : ∑ k : Fin 2, midpoint₁ k * skipWeight (skipChain.{u}.obj k) = 1 / 2 := by
    rw [Fin.sum_univ_two]
    change 1 / 2 * skipWeight skipPath + 1 / 2 * skipWeight
      (LocallyDiscreteTop.fullHom (⟨0⟩ : ULift.{u} (Fin 3)) ⟨2⟩ (by decide)) = _
    rw [w0, w1]; norm_num
  rw [hs] at h''
  exact hne (isHomeomorph_rightTranslateHom.injective h'')

/-- `Orb_{S¹}` has two different 2-simplices with the same three faces: at `G/e, G/e, G/e`, all
edges the identity, the long edge carrying the constant path at `id` in one and the loop
`s ↦ r_{exp(2πis)}` in `Map_G(G/e, G/e) ≃ₜ S¹` in the other. In the ordinary nerve of
`OrbitCat G` a 2-simplex is determined by its faces. -/
theorem orbitInfinityCategory_circle_exists_ne_faces_eq :
    ∃ σ τ : (orbitInfinityCategory Circle) _⦋2⦌, σ ≠ τ ∧
      ∀ i : Fin 3, (orbitInfinityCategory Circle).δ i σ = (orbitInfinityCategory Circle).δ i τ :=
  ⟨skipSimplex 1 rfl (fun _ _ => (mul_one 1).symm),
    skipSimplex circleLoop circleLoop_zero circleLoop_add,
    skipSimplex_ne _ _ _ _ _ _ (Ne.symm circleLoop_half_ne_one),
    fun i => skipSimplex_map_eq _ _ _ _ _ _ circleLoop_one.symm (SimplexCategory.δ i)⟩

/-- The hom-space `Map_{S¹}(G/e, G/e) ≃ₜ S¹` is not discrete: the loop `s ↦ exp(2πis)` is a
non-constant path in `S¹`. The mapping spaces of the topological orbit category remember the
topology of `G`. -/
theorem not_discreteTopology_hom_freeOrbit_circle :
    ¬ DiscreteTopology (EnrichedCategory.Hom (V := TopCat.{0}) (C := OrbitTopCat Circle)
      freeOrbit freeOrbit) := fun _ =>
  have : DiscreteTopology Circle :=
    (isHomeomorph_rightTranslateHom (G := Circle)).isEmbedding.discreteTopology
  circleLoop_half_ne_one
    ((PreconnectedSpace.constant inferInstance circleLoop.continuous).trans circleLoop_zero)

/-- The hom-space `Map_{S¹}(G/e, G/e) ≃ₜ S¹` is Hausdorff and has two points (`r_1 ≠ r_{-1}`),
so it does not carry the indiscrete topology. -/
theorem t2Space_nontrivial_hom_freeOrbit_circle :
    T2Space (EnrichedCategory.Hom (V := TopCat.{0}) (C := OrbitTopCat Circle)
      freeOrbit freeOrbit) ∧
      Nontrivial (EnrichedCategory.Hom (V := TopCat.{0}) (C := OrbitTopCat Circle)
        freeOrbit freeOrbit) :=
  ⟨(isHomeomorph_rightTranslateHom (G := Circle)).homeomorph.symm.isEmbedding.t2Space,
    ⟨⟨rightTranslateHom 1, rightTranslateHom (circleLoop (1 / 2)), fun h =>
      circleLoop_half_ne_one (isHomeomorph_rightTranslateHom.injective h).symm⟩⟩⟩

/-! ### Vertices and edges

The vertices of `Orb_G` are the closed subgroups of `G` and its edges are the `G`-maps between
the orbits, with the source of an edge at its face `δ 1` and its target at its face `δ 0`. -/

/-- The thickening of `[0]` has only the identity path. -/
theorem path_eq_edgePath_zero {i j : SimplicialThickening (ULift.{u} (Fin 1))} (p : i ⟶ j) :
    p = CoherentNerve.edgePath i.as j.as
      (SimplicialThickening.Path.le (i := i.as) (j := j.as) p) := by
  ext t
  have ht : ∀ s : ULift.{u} (Fin 1), s = t := fun s => ULift.ext _ _ (Subsingleton.elim _ _)
  exact ⟨fun _ => Or.inl (ht _).symm, fun _ => ht i.as ▸ SimplicialThickening.Path.left p⟩

/-- Every vertex of the coherent nerve of a simplicial category is the vertex of an object. -/
theorem eq_ofOrderFunctor_mk₀ {C : Type u} [Category.{u} C] [SimplicialCategory C]
    (S : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 1))) C) :
    S = CoherentNerve.ofOrderFunctor
      (CoherentNerve.down.{u} 0 ⋙ ComposableArrows.mk₀ (S.obj ⟨⟨0⟩⟩)) := by
  refine EnrichedFunctor.ext _ (fun i => ?_) (fun i j => ?_)
  · obtain ⟨⟨i⟩⟩ := i
    fin_cases i; rfl
  · obtain ⟨⟨i⟩⟩ := i
    obtain ⟨⟨j⟩⟩ := j
    fin_cases i; fin_cases j
    refine (Category.comp_id _).trans ?_
    ext d σ
    have h1 : (CoherentNerve.underlying S).map
        (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 1)) ⟨0⟩ le_rfl) = 𝟙 _ := by
      rw [CoherentNerve.edgePath_self]
      exact (CoherentNerve.underlying S).map_id _
    exact (CoherentNerve.map_app_eq_constSimplex S _ (fun p => path_eq_edgePath_zero p) d σ).trans
      (congrArg (fun f => CoherentNerve.constSimplex f d) h1)

omit [T2Space G] in
/-- The vertices of `Orb_G` are the closed subgroups of `G`: sending a vertex to its object is a
bijection onto the closed subgroups. -/
theorem bijective_obj_orbitInfinityCategory_zero :
    Function.Bijective
      (fun v : (orbitInfinityCategory G) _⦋0⦌ => (v.obj ⟨⟨0⟩⟩ : ClosedSubgroup G)) := by
  refine ⟨fun v w h => ?_, fun H => ?_⟩
  · rw [eq_ofOrderFunctor_mk₀ v, eq_ofOrderFunctor_mk₀ w]
    exact congrArg (fun X : ForgetEnrichment SSet.{u} (TransportEnrichment TopCat.toSSet.{u}
      (OrbitTopCat G)) => CoherentNerve.ofOrderFunctor
        (CoherentNerve.down.{u} 0 ⋙ ComposableArrows.mk₀ X)) h
  · exact ⟨CoherentNerve.ofOrderFunctor (CoherentNerve.down.{u} 0 ⋙ ComposableArrows.mk₀
      (H : ForgetEnrichment SSet.{u} (TransportEnrichment TopCat.toSSet.{u} (OrbitTopCat G)))),
      rfl⟩

/-- At the vertex of `Orb_G` given by the trivial subgroup, that is at the free orbit `G/e`, the
mapping object of the simplicial category whose coherent nerve is `Orb_G` is the singular complex
of `G` itself: the mapping spaces carry the topology of the group, through their singular
complexes, and not a finer or a coarser one. -/
theorem nonempty_sHom_iso_toSSet_of_orbitInfinityCategory_zero_of_toSubgroup_eq_bot
    (v : (orbitInfinityCategory G) _⦋0⦌)
    (hv : (v.obj ⟨⟨0⟩⟩ : ClosedSubgroup G).toSubgroup = ⊥) :
    Nonempty (SimplicialCategory.sHom (v.obj ⟨⟨0⟩⟩) (v.obj ⟨⟨0⟩⟩) ≅
      TopCat.toSSet.obj (TopCat.of G)) := by
  have h : (v.obj ⟨⟨0⟩⟩ : OrbitTopCat G) = freeObj := ClosedSubgroup.toSubgroup_injective hv
  rw [h]
  exact ⟨TopCat.toSSet.mapIso (TopCat.isoOfHomeo (X := TopCat.of G)
    (Y := EnrichedCategory.Hom (V := TopCat.{u}) (freeObj (G := G)) freeObj)
    isHomeomorph_rightTranslateHom.homeomorph).symm⟩

/-- The path `{0, 1}` of the thickening of `[1]`, as a vertex of its hom-complex `0 → 1`. -/
def edgeVertex : ((⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin 2))) ⟶[SSet.{u}] ⟨⟨1⟩⟩) _⦋0⦌ :=
  ComposableArrows.mk₀ (C := (⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin 2))) ⟶ ⟨⟨1⟩⟩)
    (LocallyDiscreteTop.fullHom (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (by decide))

/-- The `G`-map carried by an edge of `Orb_G`: a point of the hom-space between its two ends. -/
noncomputable def edgeHom (e : (orbitInfinityCategory G) _⦋1⦌) :
    EnrichedCategory.Hom (V := TopCat.{u}) (C := OrbitTopCat G) (e.obj ⟨⟨0⟩⟩) (e.obj ⟨⟨1⟩⟩) :=
  TopCat.toSSetObj₀Equiv ((e.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (Opposite.op ⦋0⦌) edgeVertex)

omit [T2Space G] in
/-- `Orb_G` has an edge from the vertex `G/H` to the vertex `G/K` exactly when there is a `G`-map
`G/H → G/K`. -/
theorem exists_edge_orbitInfinityCategory_iff (H K : OrbitTopCat G) :
    (∃ e : (orbitInfinityCategory G) _⦋1⦌,
      (e.obj ⟨⟨0⟩⟩ : ClosedSubgroup G) = H ∧ (e.obj ⟨⟨1⟩⟩ : ClosedSubgroup G) = K) ↔
      Nonempty (H ⟶ K) := by
  constructor
  · rintro ⟨e, rfl, rfl⟩
    exact ⟨edgeHom e⟩
  · rintro ⟨f⟩
    let H' : ForgetEnrichment SSet.{u} (TransportEnrichment TopCat.toSSet.{u} (OrbitTopCat G)) := H
    let K' : ForgetEnrichment SSet.{u} (TransportEnrichment TopCat.toSSet.{u} (OrbitTopCat G)) := K
    let p : EnrichedCategory.Hom (V := TopCat.{u}) (C := OrbitTopCat G) H K := f
    let f' : H' ⟶ K' := (eHomEquiv SSet).symm (SSet.const (TopCat.toSSetObj₀Equiv.symm p))
    exact ⟨CoherentNerve.ofOrderFunctor (CoherentNerve.down.{u} 1 ⋙ ComposableArrows.mk₁ f'),
      rfl, rfl⟩

omit [CompactSpace G] [T2Space G] in
/-- For a nontrivial group there is no `G`-map from the orbit `G/G`, a point, to the free orbit
`G/e`: its value would be a point of `G/e` fixed by all of `G`. -/
theorem not_hom_of_toSubgroup_eq_top_of_toSubgroup_eq_bot [Nontrivial G] {H K : OrbitTopCat G}
    (f : H ⟶ K) (hH : ClosedSubgroup.toSubgroup (H : ClosedSubgroup G) = ⊤)
    (hK : ClosedSubgroup.toSubgroup (K : ClosedSubgroup G) = ⊥) : False := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have hc := congrArg (fun φ : (orbit G H).obj.V ⟶ (orbit G K).obj.V =>
    φ.hom ((QuotientGroup.mk 1 : G ⧸ ClosedSubgroup.toSubgroup (H : ClosedSubgroup G)),
      PUnit.unit)) (f.hom.hom.comm g)
  change f.hom.hom.hom.hom ((QuotientGroup.mk (g * 1) :
      G ⧸ ClosedSubgroup.toSubgroup (H : ClosedSubgroup G)), PUnit.unit) =
    (g • Prod.fst (α := G ⧸ ClosedSubgroup.toSubgroup (K : ClosedSubgroup G)) (β := PUnit.{u + 1})
        (f.hom.hom.hom.hom ((QuotientGroup.mk 1 :
          G ⧸ ClosedSubgroup.toSubgroup (H : ClosedSubgroup G)), PUnit.unit)),
      Prod.snd (α := G ⧸ ClosedSubgroup.toSubgroup (K : ClosedSubgroup G)) (β := PUnit.{u + 1})
        (f.hom.hom.hom.hom ((QuotientGroup.mk 1 :
          G ⧸ ClosedSubgroup.toSubgroup (H : ClosedSubgroup G)), PUnit.unit))) at hc
  have : Subsingleton (G ⧸ ClosedSubgroup.toSubgroup (H : ClosedSubgroup G)) := by
    rw [hH]; exact QuotientGroup.subsingleton_quotient_top
  rw [Subsingleton.elim (QuotientGroup.mk (g * 1) :
    G ⧸ ClosedSubgroup.toSubgroup (H : ClosedSubgroup G)) (QuotientGroup.mk 1)] at hc
  have h2 := congrArg (Prod.fst (α := G ⧸ ClosedSubgroup.toSubgroup (K : ClosedSubgroup G))
    (β := PUnit.{u + 1})) hc
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective
    (Prod.fst (α := G ⧸ ClosedSubgroup.toSubgroup (K : ClosedSubgroup G)) (β := PUnit.{u + 1})
      (f.hom.hom.hom.hom ((QuotientGroup.mk 1 :
        G ⧸ ClosedSubgroup.toSubgroup (H : ClosedSubgroup G)), PUnit.unit)))
  rw [← ha] at h2
  have h3 : (QuotientGroup.mk a : G ⧸ ClosedSubgroup.toSubgroup (K : ClosedSubgroup G)) =
      QuotientGroup.mk (g * a) := h2
  rw [QuotientGroup.eq, hK, Subgroup.mem_bot] at h3
  exact hg (by simpa [mul_assoc] using congrArg (fun z => a * z * a⁻¹) h3)

/-- Edges of `Orb_{S¹}` run from the face `δ 1` to the face `δ 0`: there is an edge whose source
is the free orbit `G/e` and whose target is the point `G/G`, and there is no edge whose source is
`G/G` and whose target is `G/e`. In the opposite simplicial set it is the other way round. -/
theorem orbitInfinityCategory_circle_exists_edge_bot_top_and_not_exists_edge_top_bot :
    (∃ e : (orbitInfinityCategory Circle) _⦋1⦌,
        (((orbitInfinityCategory Circle).δ 1 e).obj ⟨⟨0⟩⟩ : ClosedSubgroup Circle).toSubgroup = ⊥ ∧
        (((orbitInfinityCategory Circle).δ 0 e).obj ⟨⟨0⟩⟩ : ClosedSubgroup Circle).toSubgroup = ⊤) ∧
      ¬ ∃ e : (orbitInfinityCategory Circle) _⦋1⦌,
        (((orbitInfinityCategory Circle).δ 1 e).obj ⟨⟨0⟩⟩ : ClosedSubgroup Circle).toSubgroup = ⊤ ∧
        (((orbitInfinityCategory Circle).δ 0 e).obj ⟨⟨0⟩⟩ : ClosedSubgroup Circle).toSubgroup =
          ⊥ := by
  refine ⟨?_, ?_⟩
  · obtain ⟨e, h0, h1⟩ := (exists_edge_orbitInfinityCategory_iff (G := Circle) freeObj topObj).2
      (hom_topObj_subsingleton_nonempty freeObj).2
    exact ⟨e, congrArg ClosedSubgroup.toSubgroup h0, congrArg ClosedSubgroup.toSubgroup h1⟩
  · rintro ⟨e, h0, h1⟩
    have : Nontrivial Circle := ⟨⟨circleLoop (1 / 2), 1, circleLoop_half_ne_one⟩⟩
    exact not_hom_of_toSubgroup_eq_top_of_toSubgroup_eq_bot (edgeHom e) h0 h1

/-! ### Homotopy coherence

`Orb_G` is an ∞-category, and for `G = S¹` composites are not determined by the composable
pairs: the loop in `Map_G(G/e, G/e) ≃ₜ S¹` gives 2-simplices with the same two outer edges and
different long edges. -/

omit [T2Space G] in
/-- `Orb_G` is a quasicategory: the mapping objects of the topological orbit category are
singular complexes, which are Kan complexes. -/
theorem quasicategory_orbitInfinityCategory : SSet.Quasicategory (orbitInfinityCategory G) :=
  haveI : ∀ X Y : ForgetEnrichment SSet.{u} (TransportEnrichment TopCat.toSSet.{u}
      (OrbitTopCat G)), SSet.KanComplex (SimplicialCategory.sHom X Y) := fun _ _ =>
    TopCat.kanComplex_toSSet_obj _
  CoherentNerve.quasicategory_simplicialNerve

/-- The faces of a skip simplex along a `θ : [1] → [2]` other than the long edge `0 ↦ 0, 1 ↦ 2`
do not depend on the one-parameter subgroup. -/
theorem skipSimplex_map_eq_of_ne (ψ ψ' : C(ℝ, G)) (hψ0 : ψ 0 = 1) (hψ'0 : ψ' 0 = 1)
    (hψ : ∀ a b, ψ (a + b) = ψ a * ψ b) (hψ' : ∀ a b, ψ' (a + b) = ψ' a * ψ' b)
    (θ : ⦋1⦌ ⟶ ⦋2⦌) (hθ : θ.toOrderHom 0 ≠ 0 ∨ θ.toOrderHom 1 ≠ 2) :
    (orbitInfinityCategory G).map θ.op (skipSimplex ψ hψ0 hψ) =
      (orbitInfinityCategory G).map θ.op (skipSimplex ψ' hψ'0 hψ') := by
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun X Y => (Category.comp_id _).trans ?_
  ext n x
  apply (TopCat.toSSetObjEquiv _ n).injective
  ext t
  have hx : ∀ k, x.obj k = x.obj 0 := fun k => path_fin_two_eq _ _
  let F := SimplicialThickening.functorMap θ.toOrderHom.uliftMap X Y
  change rightTranslateHom (ψ (∑ k, t k * skipWeight (F.obj (x.obj k)))) =
    rightTranslateHom (ψ' (∑ k, t k * skipWeight (F.obj (x.obj k))))
  simp only [hx, ← Finset.sum_mul, stdSimplex.sum_eq_one, one_mul]
  have h0 : skipWeight (F.obj (x.obj 0)) = 0 := by
    refine if_neg fun hs => ?_
    have h1 : (θ.toOrderHom X.as.down).val < 1 := hs.2.1
    have h2 : 1 < (θ.toOrderHom Y.as.down).val := hs.2.2
    have hXY : X.as.down ≤ Y.as.down :=
      SimplicialThickening.Path.le (i := X.as) (j := Y.as) (x.obj 0)
    obtain ⟨a, ha⟩ : ∃ a, X.as.down = a := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, Y.as.down = b := ⟨_, rfl⟩
    rw [ha] at h1 hXY
    rw [hb] at h2 hXY
    have h3 := (θ.toOrderHom b).isLt
    fin_cases a <;> fin_cases b
    · omega
    · rcases hθ with hθ | hθ
      · exact hθ (Fin.ext (by simpa using h1))
      · exact hθ (Fin.ext (by simp at h2 h3 ⊢; omega))
    · exact absurd hXY (by decide)
    · omega
  rw [h0, hψ0, hψ'0]

/-- The point of the topological `0`-simplex. -/
noncomputable def point₀ : stdSimplex ℝ (Fin 1) :=
  ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩

/-- The long edge `0 → 2` of a skip simplex carries `r_{ψ(1)}`: skip simplices with the same long
edge have one-parameter subgroups that agree at `1`. -/
theorem skipSimplex_δ_one_eq (ψ ψ' : C(ℝ, G)) (hψ0 : ψ 0 = 1) (hψ'0 : ψ' 0 = 1)
    (hψ : ∀ a b, ψ (a + b) = ψ a * ψ b) (hψ' : ∀ a b, ψ' (a + b) = ψ' a * ψ' b)
    (h : (orbitInfinityCategory G).δ 1 (skipSimplex ψ hψ0 hψ) =
      (orbitInfinityCategory G).δ 1 (skipSimplex ψ' hψ'0 hψ')) : ψ 1 = ψ' 1 := by
  have key : ∀ F : (orbitInfinityCategory G) _⦋1⦌,
      (orbitInfinityCategory G).δ 1 (skipSimplex ψ hψ0 hψ) = F →
      HEq ((F.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (Opposite.op ⦋0⦌) edgeVertex)
        ((((orbitInfinityCategory G).δ 1 (skipSimplex ψ hψ0 hψ)).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app
          (Opposite.op ⦋0⦌) edgeVertex) := by
    rintro F rfl; rfl
  have h' := (eq_of_heq
    (key ((orbitInfinityCategory G).δ 1 (skipSimplex ψ' hψ'0 hψ')) h)).symm
  have h'' := congrArg (fun s => TopCat.toSSetObjEquiv _ _ s point₀) h'
  let F := SimplicialThickening.functorMap (SimplexCategory.δ (1 : Fin 3)).toOrderHom.uliftMap
    (⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin 2))) ⟨⟨1⟩⟩
  change rightTranslateHom (ψ (∑ k : Fin 1, point₀ k * skipWeight (F.obj (edgeVertex.obj k)))) =
    rightTranslateHom (ψ' (∑ k : Fin 1, point₀ k * skipWeight (F.obj (edgeVertex.obj k)))) at h''
  have w : skipWeight (F.obj (edgeVertex.{u}.obj 0)) = 1 := if_pos ⟨fun hmem => by
    obtain ⟨t, -, ht⟩ := hmem
    exact Fin.succAbove_ne 1 t.down (congrArg ULift.down ht), by decide, by decide⟩
  have hs : ∑ k : Fin 1, point₀ k * skipWeight (F.obj (edgeVertex.{u}.obj k)) = 1 := by
    rw [Fin.sum_univ_one, w]
    exact mul_one _
  rw [hs] at h''
  exact isHomeomorph_rightTranslateHom.injective h''

/-- The one-parameter subgroup `s ↦ exp(πis)` of the circle, which is at `-1` for `s = 1`. -/
noncomputable def halfLoop : C(ℝ, Circle) := circleLoop.comp ⟨fun s => s / 2, by fun_prop⟩

/-- The half loop starts at `1`. -/
theorem halfLoop_zero : halfLoop 0 = 1 := by
  simp only [halfLoop, ContinuousMap.comp_apply, ContinuousMap.coe_mk, zero_div, circleLoop_zero]

/-- The half loop is a one-parameter subgroup. -/
theorem halfLoop_add (a b : ℝ) : halfLoop (a + b) = halfLoop a * halfLoop b := by
  simp only [halfLoop, ContinuousMap.comp_apply, ContinuousMap.coe_mk, add_div, circleLoop_add]

/-- In `Orb_{S¹}` the two outer edges of a 2-simplex do not determine its long edge: at
`G/e, G/e, G/e` with both outer edges the identity, the long edge is the identity for the
constant path in `Map_G(G/e, G/e) ≃ₜ S¹` and the right translation `r_{-1}` for the path
`s ↦ r_{exp(πis)}` from the identity to `r_{-1}`. In the nerve of a category, and in the coherent
nerve of a category with discrete mapping spaces, the long edge is the composite of the two
outer edges. -/
theorem orbitInfinityCategory_circle_exists_spine_eq_long_ne :
    ∃ σ τ : (orbitInfinityCategory Circle) _⦋2⦌,
      (orbitInfinityCategory Circle).δ 0 σ = (orbitInfinityCategory Circle).δ 0 τ ∧
      (orbitInfinityCategory Circle).δ 2 σ = (orbitInfinityCategory Circle).δ 2 τ ∧
      (orbitInfinityCategory Circle).δ 1 σ ≠ (orbitInfinityCategory Circle).δ 1 τ :=
  ⟨skipSimplex 1 rfl (fun _ _ => (mul_one 1).symm), skipSimplex halfLoop halfLoop_zero halfLoop_add,
    skipSimplex_map_eq_of_ne _ _ _ _ _ _ (SimplexCategory.δ 0) (Or.inl (by decide)),
    skipSimplex_map_eq_of_ne _ _ _ _ _ _ (SimplexCategory.δ 2) (Or.inr (by decide)),
    fun h => circleLoop_half_ne_one (skipSimplex_δ_one_eq _ _ _ _ _ _ h).symm⟩

end ContAction

end
