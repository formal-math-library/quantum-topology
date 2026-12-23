import Canon.AlgebraicTopology.Quasicategory.Seq
import Canon.Lemmas.Topology.DeltaGeneratedWeakEquiv
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.SingleObj

universe u

open CategoryTheory Opposite Simplicial SimplexCategory unitInterval

namespace SeqSanity

/-- `d₁ s₀ = id` on `n`-simplices. -/
lemma δ_one_σ_zero (X : SimplicialObject TopCat.{u}) {n : ℕ} (x : X _⦋n⦌) :
    X.δ 1 (X.σ 0 x) = x :=
  ConcreteCategory.congr_hom (X.δ_comp_σ_succ' (i := 0) (j := 1) (by simp)) x

/-- `d₀ s₀ = id` on `n`-simplices. -/
lemma δ_zero_σ_zero (X : SimplicialObject TopCat.{u}) {n : ℕ} (x : X _⦋n⦌) :
    X.δ 0 (X.σ 0 x) = x :=
  ConcreteCategory.congr_hom (X.δ_comp_σ_self' (i := 0) (j := 0) (by simp)) x

/-- `d₂ s₀ = s₀ d₁` on `1`-simplices. -/
lemma δ_two_σ_zero (X : SimplicialObject TopCat.{u}) (w : X _⦋1⦌) :
    X.δ 2 (X.σ 0 w) = X.σ 0 (X.δ 1 w) :=
  ConcreteCategory.congr_hom (X.δ_comp_σ_of_gt (i := 1) (j := 0) (by decide)) w

/-- Points joined by a path in a discrete space are equal. -/
lemma eq_of_joined_discrete {Z : Type*} [TopologicalSpace Z] [DiscreteTopology Z] {a b : Z}
    (h : Joined a b) : a = b := by
  obtain ⟨p⟩ := h
  simpa using PreconnectedSpace.constant inferInstance p.continuous (x := 0) (y := 1)

/-- The identity of a Δ-generated space is a weak homotopy equivalence. -/
lemma weq_id (Z : DeltaGenerated.{u}) : DeltaGenerated.weakHomotopyEquivalences (𝟙 Z) := by
  refine ⟨?_, fun n x => ?_⟩
  · convert Function.bijective_id
    funext q
    obtain ⟨a, rfl⟩ := ZerothHomotopy.mk_surjective q
    rfl
  · refine ⟨fun a b h => ?_, fun b => ⟨b, ?_⟩⟩
    · induction a using Quotient.inductionOn
      induction b using Quotient.inductionOn
      exact h
    · induction b using Quotient.inductionOn
      rfl

/-- The point `(f, constant path)` of `Maps(x, y)` given by an edge `f` from `x` to `y`. -/
def edgePt (X : SimplicialObject TopCat.{u}) {x y : X _⦋0⦌} (f : X _⦋1⦌)
    (h : (X.δ 1 f, X.δ 0 f) = (x, y)) : X.MappingSpace x y :=
  ContinuousMap.toHomotopyPullback _ _ ⟨(f, PUnit.unit), h⟩

/-- The identity point `(s₀ x, constant path)` of `Maps(x, x)`. -/
def idPt (X : SimplicialObject TopCat.{u}) (x : X _⦋0⦌) : X.MappingSpace x x :=
  edgePt X (X.σ 0 x) (Prod.ext (SeqSanity.δ_one_σ_zero X x) (SeqSanity.δ_zero_σ_zero X x))

/-- With discrete levels, every map from a preconnected space to a mapping space is constant. -/
lemma maps_eq_of_discrete (X : SimplicialObject TopCat.{u}) [∀ n, DiscreteTopology (X.obj n)]
    {x y : X _⦋0⦌} {Z : Type} [TopologicalSpace Z] [PreconnectedSpace Z]
    (p : C(Z, X.MappingSpace x y)) (a b : Z) : p a = p b := by
  have hc : Continuous fun z => (p z).1 := continuous_subtype_val.comp p.continuous
  refine Subtype.ext (Prod.ext (ContinuousMap.ext fun s => ?_)
    (Prod.ext ?_ (Subsingleton.elim _ _)))
  · exact PreconnectedSpace.constant inferInstance
      ((continuous_eval_const s).comp (continuous_fst.comp hc))
  · exact PreconnectedSpace.constant inferInstance (continuous_fst.comp (continuous_snd.comp hc))

/-- The path `t ↦ max s t` from `s` to `1` in the unit interval. -/
def pathToOne (s : I) : Path s 1 where
  toFun t := ⟨max s.1 t.1, le_max_of_le_left s.2.1, max_le s.2.2 t.2.2⟩
  continuous_toFun := (continuous_const.max continuous_subtype_val).subtype_mk _
  source' := Subtype.ext (max_eq_left s.2.1)
  target' := Subtype.ext (max_eq_right s.2.2)

/-- `Seq•` of the discrete category on `Bool`: the constant simplicial space. -/
def discreteBool : SimplicialObject TopCat.{0} :=
  (Functor.const SimplexCategoryᵒᵖ).obj (TopCat.of Bool)

instance (n : SimplexCategoryᵒᵖ) : DiscreteTopology (discreteBool.obj n) :=
  inferInstanceAs (DiscreteTopology Bool)

/-- `Seq•` of the indiscrete category on `Bool`: `n`-simplices are all maps `[n] → Bool`. -/
def chaotic : SimplicialObject TopCat.{0} where
  obj n := TopCat.of (Fin (n.unop.len + 1) → Bool)
  map θ := TopCat.ofHom ⟨fun a => a ∘ θ.unop.toOrderHom, continuous_of_discreteTopology⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance (n : SimplexCategoryᵒᵖ) : DiscreteTopology (chaotic.obj n) :=
  inferInstanceAs (DiscreteTopology (Fin _ → Bool))

/-- The functor from the discrete to the indiscrete category on `Bool`. -/
def toChaotic : discreteBool ⟶ chaotic where
  app _ := TopCat.ofHom ⟨fun b _ => b, continuous_of_discreteTopology⟩
  naturality _ _ _ := rfl

/-- The object `true` of `discreteBool`. -/
def bTrue : discreteBool _⦋0⦌ := (true : Bool)

/-- The object `false` of `discreteBool`. -/
def bFalse : discreteBool _⦋0⦌ := (false : Bool)

/-- The edge `true → false` of `chaotic`. -/
def etf : chaotic _⦋1⦌ := ![true, false]

/-- The edge `false → true` of `chaotic`. -/
def eft : chaotic _⦋1⦌ := ![false, true]

/-- The object `true` of `chaotic`. -/
def vt : chaotic _⦋0⦌ := fun _ => true

/-- The `n`-simplices of the nerve of `AddCircle 1`: `[n] → AddCircle 1` normalised at `0`
(`(g₁, …, gₙ)` is `a` with `gᵢ = a i - a (i - 1)`). -/
abbrev CircleSimplex (n : ℕ) : Type := {a : Fin (n + 1) → AddCircle (1 : ℝ) // a 0 = 0}

/-- The nerve of the topological group `AddCircle 1`: `θ : [m] → [n]` acts by
`a ↦ (j ↦ a (θ j) - a (θ 0))`. One object; `X_1 ≅ AddCircle 1`. -/
abbrev circleNerve : SimplicialObject TopCat.{0} where
  obj n := TopCat.of (CircleSimplex n.unop.len)
  map θ := TopCat.ofHom ⟨fun a => ⟨fun j => a.1 (θ.unop.toOrderHom j) - a.1 (θ.unop.toOrderHom 0),
      sub_self _⟩, Continuous.subtype_mk (continuous_pi fun j =>
        ((continuous_apply (θ.unop.toOrderHom j)).comp continuous_subtype_val).sub
          ((continuous_apply (θ.unop.toOrderHom 0)).comp continuous_subtype_val)) _⟩
  map_id n := by
    ext a
    simp [a.2]
  map_comp θ θ' := by
    ext a
    simp

instance : Subsingleton (CircleSimplex 0) :=
  ⟨fun a b => Subtype.ext (funext fun i => by fin_cases i; exact a.2.trans b.2.symm)⟩

/-- The unique object of `circleNerve`. -/
def circleVertex : circleNerve _⦋0⦌ := (⟨fun _ => 0, rfl⟩ : CircleSimplex 0)

/-- The edge `[t] ∈ AddCircle 1` of `circleNerve`. -/
def circleEdge (t : I) : circleNerve _⦋1⦌ :=
  (⟨![0, ((t : ℝ) : AddCircle (1 : ℝ))], rfl⟩ : CircleSimplex 1)

/-- The point `(f, constant path)` of `Maps(∗, ∗)` of `circleNerve` given by an edge `f`. -/
def circlePt (f : circleNerve _⦋1⦌) : circleNerve.maps circleVertex circleVertex :=
  edgePt circleNerve f (Subsingleton.elim (α := CircleSimplex 0 × CircleSimplex 0) _ _)

/-- The loop `t ↦ [t]` in `Maps(∗, ∗)` of `circleNerve`, based at the identity edge `[0]`. -/
def circleLoop : Path (circlePt (circleEdge 0)) (circlePt (circleEdge 0)) where
  toFun t := circlePt (circleEdge t)
  continuous_toFun := by
    refine (ContinuousMap.toHomotopyPullback _ _).continuous.comp
      (Continuous.subtype_mk (Continuous.prodMk ?_ continuous_const) _)
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i
    · exact continuous_const
    · exact (AddCircle.continuous_mk' 1).comp continuous_subtype_val
  source' := rfl
  target' := by
    refine congrArg circlePt (Subtype.ext (funext fun i => ?_))
    fin_cases i
    · rfl
    · exact (AddCircle.coe_period (p := (1 : ℝ))).trans (by simp [circleEdge])

/-- The projection `Maps(∗, ∗) → AddCircle 1` of `circleNerve`: the edge's last vertex. -/
def circleProj : C(circleNerve.maps circleVertex circleVertex, AddCircle (1 : ℝ)) :=
  ⟨fun φ => φ.1.2.1.1 1, (continuous_apply 1).comp (continuous_subtype_val.comp
    (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)))⟩

/-- The constant simplicial space on the unit interval (homotopy discrete, not discrete). -/
def constUnitInterval : SimplicialObject TopCat.{0} :=
  (Functor.const SimplexCategoryᵒᵖ).obj (TopCat.of I)

/-- The convex combination `a + t (b - a)` in the unit interval. -/
def mixI (t a b : I) : I :=
  ⟨a + t * (b - a), by nlinarith [a.2.1, a.2.2, b.2.1, b.2.2, t.2.1, t.2.2],
    by nlinarith [a.2.1, a.2.2, b.2.1, b.2.2, t.2.1, t.2.2]⟩

/-- `mixI` is jointly continuous. -/
@[fun_prop]
lemma continuous_mixI {Z : Type*} [TopologicalSpace Z] {f g h : Z → I} (hf : Continuous f)
    (hg : Continuous g) (hh : Continuous h) : Continuous fun z => mixI (f z) (g z) (h z) :=
  ((continuous_subtype_val.comp hg).add ((continuous_subtype_val.comp hf).mul
    ((continuous_subtype_val.comp hh).sub (continuous_subtype_val.comp hg)))).subtype_mk _

/-- `mixI t a a = a`. -/
lemma mixI_self (t a : I) : mixI t a a = a := Subtype.ext (by simp [mixI])

/-- `mixI 0 a b = a`. -/
lemma mixI_zero (a b : I) : mixI 0 a b = a := Subtype.ext (by simp [mixI])

/-- `mixI 1 a b = b`. -/
lemma mixI_one (a b : I) : mixI 1 a b = b := Subtype.ext (by simp [mixI])

/-- The straight-line combination of two points of a mapping space of `constUnitInterval`
(pointwise on the path, and on the edge). -/
def combI {x y : constUnitInterval _⦋0⦌} (t : I) (a b : constUnitInterval.maps x y) :
    constUnitInterval.maps x y :=
  ⟨(⟨fun s => (mixI t (a.1.1 s).1 (b.1.1 s).1, mixI t (a.1.1 s).2 (b.1.1 s).2), by fun_prop⟩,
    mixI t a.1.2.1 b.1.2.1, PUnit.unit), by
      have ha : a.1.1 0 = (a.1.2.1, a.1.2.1) := a.2.1
      have hb : b.1.1 0 = (b.1.2.1, b.1.2.1) := b.2.1
      show (_, _) = (mixI t a.1.2.1 b.1.2.1, mixI t a.1.2.1 b.1.2.1)
      simp only [ha, hb], by
      have ha : a.1.1 1 = (x, y) := a.2.2
      have hb : b.1.1 1 = (x, y) := b.2.2
      show (_, _) = (x, y)
      simp only [ha, hb]
      exact Prod.ext (mixI_self _ _) (mixI_self _ _)⟩

/-- `combI` is jointly continuous. -/
lemma continuous_combI {x y : constUnitInterval _⦋0⦌} :
    Continuous fun q : I × constUnitInterval.maps x y × constUnitInterval.maps x y =>
      combI q.1 q.2.1 q.2.2 := by
  refine Continuous.subtype_mk (Continuous.prodMk ?_ (Continuous.prodMk ?_ continuous_const)) _
  · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have hγ : Continuous fun q : constUnitInterval.maps x y => q.1.1 :=
      continuous_fst.comp continuous_subtype_val
    have e1 : Continuous
        fun r : (I × constUnitInterval.maps x y × constUnitInterval.maps x y) × I =>
        r.1.2.1.1.1 r.2 :=
      continuous_eval.comp
        ((hγ.comp (continuous_fst.comp (continuous_snd.comp continuous_fst))).prodMk continuous_snd)
    have e2 : Continuous
        fun r : (I × constUnitInterval.maps x y × constUnitInterval.maps x y) × I =>
        r.1.2.2.1.1 r.2 :=
      continuous_eval.comp
        ((hγ.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))).prodMk continuous_snd)
    exact (continuous_mixI (continuous_fst.comp continuous_fst) (continuous_fst.comp e1)
      (continuous_fst.comp e2)).prodMk (continuous_mixI (continuous_fst.comp continuous_fst)
        (continuous_snd.comp e1) (continuous_snd.comp e2))
  · have hf : Continuous fun q : constUnitInterval.maps x y => q.1.2.1 :=
      continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
    exact continuous_mixI continuous_fst (hf.comp (continuous_fst.comp continuous_snd))
      (hf.comp (continuous_snd.comp continuous_snd))

/-- Points of a mapping space of `constUnitInterval` with the same path and edge are equal. -/
lemma maps_constUnitInterval_ext {x y : constUnitInterval _⦋0⦌}
    {a b : constUnitInterval.maps x y} (h₁ : a.1.1 = b.1.1) (h₂ : a.1.2.1 = b.1.2.1) : a = b :=
  Subtype.ext (Prod.ext h₁ (Prod.ext h₂ (Subsingleton.elim _ _)))

/-- `combI t a a = a`. -/
lemma combI_self {x y : constUnitInterval _⦋0⦌} (t : I) (a : constUnitInterval.maps x y) :
    combI t a a = a :=
  maps_constUnitInterval_ext (ContinuousMap.ext fun _ =>
    Prod.ext (mixI_self _ _) (mixI_self _ _)) (mixI_self _ _)

/-- `combI 0 a b = a`. -/
lemma combI_zero {x y : constUnitInterval _⦋0⦌} (a b : constUnitInterval.maps x y) :
    combI 0 a b = a :=
  maps_constUnitInterval_ext (ContinuousMap.ext fun _ =>
    Prod.ext (mixI_zero _ _) (mixI_zero _ _)) (mixI_zero _ _)

/-- `combI 1 a b = b`. -/
lemma combI_one {x y : constUnitInterval _⦋0⦌} (a b : constUnitInterval.maps x y) :
    combI 1 a b = b :=
  maps_constUnitInterval_ext (ContinuousMap.ext fun _ =>
    Prod.ext (mixI_one _ _) (mixI_one _ _)) (mixI_one _ _)

/-- Isomorphisms of Δ-generated spaces are weak homotopy equivalences. -/
lemma weq_of_isIso {A B : DeltaGenerated.{u}} (f : A ⟶ B) [IsIso f] :
    DeltaGenerated.weakHomotopyEquivalences f := by
  have gf : ∀ a, (inv f).hom.hom (f.hom.hom a) = a := fun a =>
    congrArg (fun h => h.hom.hom a) (IsIso.hom_inv_id f)
  have fg : ∀ b, f.hom.hom ((inv f).hom.hom b) = b := fun b =>
    congrArg (fun h => h.hom.hom b) (IsIso.inv_hom_id f)
  refine ⟨⟨?_, ?_⟩, fun n x => ⟨?_, ?_⟩⟩
  · intro a b hab
    induction a with | mk a => ?_
    induction b with | mk b => ?_
    obtain ⟨p⟩ := Quotient.exact hab
    rw [← gf a, ← gf b]
    exact ZerothHomotopy.sound (p.map (inv f).hom.hom.continuous)
  · intro c
    induction c with | mk b => ?_
    exact ⟨ZerothHomotopy.mk ((inv f).hom.hom b), congrArg ZerothHomotopy.mk (fg b)⟩
  · intro a b hab
    induction a using Quotient.inductionOn' with | h p => ?_
    induction b using Quotient.inductionOn' with | h q => ?_
    have H := (Quotient.exact hab).comp_continuousMap (inv f).hom.hom
    have hp : ∀ {Z : Type} [TopologicalSpace Z] (r : C(Z, A.obj)),
        (inv f).hom.hom.comp (f.hom.hom.comp r) = r := fun r => by ext y; exact gf _
    apply Quotient.sound
    change ((inv f).hom.hom.comp (f.hom.hom.comp p.1)).HomotopicRel
      ((inv f).hom.hom.comp (f.hom.hom.comp q.1)) _ at H
    rwa [hp, hp] at H
  · intro c
    induction c using Quotient.inductionOn' with | h q => ?_
    refine ⟨Quotient.mk' ⟨(inv f).hom.hom.comp q.1, fun y hy => ?_⟩, ?_⟩
    · simp [q.2 y hy]
    · show Quotient.mk' _ = Quotient.mk' q
      congr 1
      apply Subtype.ext
      ext y
      exact fg _

/-- `Seq•` of the walking arrow `0 → 1`: the nerve of the poset `Fin 2`, with discrete levels. -/
abbrev walkingArrow : SimplicialObject TopCat.{0} := nerve (Fin 2) ⋙ TopCat.discrete

instance (n : SimplexCategoryᵒᵖ) : DiscreteTopology (walkingArrow.obj n) :=
  inferInstanceAs (DiscreteTopology (TopCat.discrete.obj _))

/-- The object `i` of the walking arrow. -/
def arrowVertex (i : Fin 2) : walkingArrow _⦋0⦌ := ComposableArrows.mk₀ i

/-- In the walking arrow there is no map `1 → 0`. -/
lemma maps_walkingArrow_isEmpty : IsEmpty (walkingArrow.maps (arrowVertex 1) (arrowVertex 0)) := by
  refine ⟨fun ⟨⟨γ, e, u⟩, h0, h1⟩ => ?_⟩
  have := PreconnectedSpace.constant inferInstance γ.continuous (x := 0) (y := 1)
  rw [h0, h1] at this
  obtain ⟨h, h'⟩ := Prod.mk.inj this
  have a0 := congrArg (fun F : ComposableArrows (Fin 2) 0 => F.obj 0) h
  have a1 := congrArg (fun F : ComposableArrows (Fin 2) 0 => F.obj 0) h'
  change (e : ComposableArrows (Fin 2) 1).obj 0 = 1 at a0
  change (e : ComposableArrows (Fin 2) 1).obj 1 = 0 at a1
  have hle := leOfHom ((e : ComposableArrows (Fin 2) 1).map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
  rw [a0, a1] at hle
  exact absurd hle (by decide)

end SeqSanity

namespace CategoryTheory.SimplicialObject

open SeqSanity

/-- Every edge `f` gives a point of `Maps(d₁ f, d₀ f)`: source `d₁`, target `d₀`. -/
theorem maps_nonempty_of_edge (X : SimplicialObject TopCat.{u}) (f : X _⦋1⦌) :
    Nonempty (X.maps (X.δ 1 f) (X.δ 0 f)) :=
  ⟨edgePt X f rfl⟩

/-- In the discrete category on `Bool` there is no map `true → false`. -/
theorem maps_discreteBool_isEmpty : IsEmpty (discreteBool.maps bTrue bFalse) := by
  refine ⟨fun φ => ?_⟩
  obtain ⟨⟨γ, f, u⟩, h0, h1⟩ := φ
  have hc : γ 0 = γ 1 := PreconnectedSpace.constant inferInstance γ.continuous
  have h := h0.symm.trans (hc.trans h1)
  have h₁ : f = true := by have := congrArg (fun p => p.1) h; exact this
  have h₂ : f = false := by have := congrArg (fun p => p.2) h; exact this
  exact Bool.noConfusion (h₁.symm.trans h₂)

/-- A simplicial space with discrete levels (`Seq•` of any ordinary category, parallel maps
allowed) is ordinary. -/
theorem isOrdinary_of_discrete (X : SimplicialObject TopCat.{u})
    [∀ n, DiscreteTopology (X.obj n)] : X.IsOrdinary := by
  intro x y φ n
  have key : ∀ (r : GenLoop (Fin (n + 1)) (X.maps x y) φ) (t : Fin (n + 1) → I), r.1 t = φ :=
    fun r t => (maps_eq_of_discrete X r.1 t (fun _ => 0)).trans (r.2 _ ⟨0, Or.inl rfl⟩)
  refine ⟨fun a b => Quotient.inductionOn₂ a b fun p q => congrArg _ ?_⟩
  exact Subtype.ext (ContinuousMap.ext fun t => (key p t).trans (key q t).symm)

/-- The nerve of the topological group `AddCircle 1` is not ordinary: its one mapping space is
`AddCircle 1`, and the loop of edges `t ↦ [t]` is not null-homotopic (its lift to `ℝ` along the
covering `ℝ → AddCircle 1` ends at `1`, the lift of the constant loop at `0`), so `π₁ ≠ 0`. -/
theorem not_isOrdinary_circleNerve : ¬ SeqSanity.circleNerve.IsOrdinary := by
  open SeqSanity in
  intro h
  have := h circleVertex circleVertex (circlePt (circleEdge 0)) 0
  have : Subsingleton (FundamentalGroup (circleNerve.maps circleVertex circleVertex)
      (circlePt (circleEdge 0))) := HomotopyGroup.pi1EquivFundamentalGroup.symm.subsingleton
  have hq := Subsingleton.elim (α := FundamentalGroup _ (circlePt (circleEdge 0)))
    (FundamentalGroup.fromPath ⟦circleLoop⟧) (FundamentalGroup.fromPath ⟦Path.refl _⟧)
  have hh := (Path.Homotopic.Quotient.eq.mp hq).map circleProj
  have cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  have key := cov.liftPath_apply_one_eq_of_homotopicRel hh 0 rfl rfl
  have e₀ : ∀ h0, cov.liftPath (circleLoop.map circleProj.continuous).toContinuousMap 0 h0 =
      ⟨Subtype.val, continuous_subtype_val⟩ := fun h0 =>
    ((cov.eq_liftPath_iff' h0).mpr ⟨funext fun _ => rfl, rfl⟩).symm
  have e₁ : ∀ h0, cov.liftPath ((Path.refl (circlePt (circleEdge 0))).map
      circleProj.continuous).toContinuousMap 0 h0 = ContinuousMap.const I (0 : ℝ) := fun h0 =>
    ((cov.eq_liftPath_iff' h0).mpr ⟨funext fun _ => rfl, rfl⟩).symm
  exact one_ne_zero (((congrArg (fun Γ : C(I, ℝ) => Γ 1) (e₀ _)).symm.trans key).trans
    (congrArg (fun Γ : C(I, ℝ) => Γ 1) (e₁ _)))

theorem isOrdinary_constUnitInterval : SeqSanity.constUnitInterval.IsOrdinary := by
  open SeqSanity in
  intro x y φ n
  refine ⟨fun a b => Quotient.inductionOn₂ a b fun p q => _root_.Quotient.sound ?_⟩
  exact ⟨{ toFun := fun tc => combI tc.1 (p tc.2) (q tc.2)
           continuous_toFun := continuous_combI.comp (continuous_fst.prodMk
             ((p.1.continuous.comp continuous_snd).prodMk (q.1.continuous.comp continuous_snd)))
           map_zero_left := fun _ => combI_zero _ _
           map_one_left := fun _ => combI_one _ _
           prop' := fun t c hc => by
             have hp : p c = φ := p.2 c hc
             have hq : q c = φ := q.2 c hc
             simp only [ContinuousMap.coe_mk, hp, hq, combI_self]
             exact hp.symm }⟩

/-- The identity `s₀ x` is an isomorphism. -/
theorem isIsoMap_idPt (X : SimplicialObject TopCat.{u}) (x : X _⦋0⦌) : X.IsIsoMap (idPt X x) := by
  have hc : X.IsClassOf (X.σ 0 x) (.mk (idPt X x)) := ⟨_, rfl⟩
  have hs : X.Composes (.mk (idPt X x)) (.mk (idPt X x)) (.mk (idPt X x)) :=
    ⟨X.σ 0 (X.σ 0 x), idPt X x, idPt X x, idPt X x,
      ((SeqSanity.δ_two_σ_zero X _).trans (congrArg _ (SeqSanity.δ_one_σ_zero X x))).symm,
      (SeqSanity.δ_zero_σ_zero X (X.σ 0 x)).symm, (SeqSanity.δ_one_σ_zero X (X.σ 0 x)).symm,
      fun _ => ⟨rfl, (SeqSanity.δ_zero_σ_zero X x).trans (SeqSanity.δ_one_σ_zero X x).symm, rfl⟩,
      rfl, rfl, rfl⟩
  exact ⟨_, _, _, hc, hc, hs, hs⟩

/-- In the indiscrete category on `Bool` the non-identity edge `true → false` is an isomorphism
(its inverse is `false → true`). -/
theorem chaotic_isIsoMap_etf : chaotic.IsIsoMap (edgePt chaotic etf rfl) := by
  have hψ : (chaotic.δ 1 eft, chaotic.δ 0 eft) = (chaotic.δ 0 etf, chaotic.δ 1 etf) :=
    Prod.ext (funext fun i => by fin_cases i; rfl) (funext fun i => by fin_cases i; rfl)
  refine ⟨.mk (edgePt chaotic eft hψ), .mk (idPt chaotic _), .mk (idPt chaotic _), ⟨_, rfl⟩,
    ⟨_, rfl⟩, ⟨(![true, false, true] : Fin 3 → Bool), _, _, _, ?_, ?_, ?_, ?_, rfl, rfl, rfl⟩,
    ⟨(![false, true, false] : Fin 3 → Bool), _, _, _, ?_, ?_, ?_, ?_, rfl, rfl, rfl⟩⟩
  all_goals first
    | exact funext fun i => by fin_cases i <;> rfl
    | exact fun _ => ⟨funext fun i => by fin_cases i; rfl, funext fun i => by fin_cases i; rfl,
        funext fun i => by fin_cases i; rfl⟩

/-- In the walking arrow `0 → 1` no map `0 → 1` is an isomorphism: an inverse would be a point of
`Maps(1, 0)`, which is empty. (`Maps(0, 1)` is nonempty, by `maps_nonempty_of_edge`.) -/
theorem not_isIsoMap_walkingArrow
    (φ : walkingArrow.MappingSpace (arrowVertex 0) (arrowVertex 1)) :
    ¬ walkingArrow.IsIsoMap φ := by
  rintro ⟨b, -⟩
  induction b with | mk ψ => exact maps_walkingArrow_isEmpty.false ψ

/-- Agreement with `levelwiseWeakEquivalences` (qt-def-weak-equivalence-of-segal-spaces):
`IsEquivalence F` is the levelwise weak equivalence condition on the Δ-generated coreflection. -/
theorem isEquivalence_iff_levelwiseWeakEquivalences {X Y : SimplicialObject TopCat.{u}}
    (F : X ⟶ Y) : IsEquivalence F ↔
      levelwiseWeakEquivalences (Functor.whiskerRight F TopCat.toDeltaGenerated) :=
  Iff.rfl

/-- The identity functor is an equivalence. -/
theorem isEquivalence_id (X : SimplicialObject TopCat.{u}) : IsEquivalence (𝟙 X) := fun n => by
  rw [NatTrans.id_app, Functor.map_id]
  exact SeqSanity.weq_id _

/-- The functor from the discrete to the indiscrete category on `Bool` is a bijection on objects
but not an equivalence: `Seq_1` is not a weak equivalence (the edge `true → false` is missed). -/
theorem not_isEquivalence_toChaotic : ¬ IsEquivalence toChaotic := by
  intro h
  let e' : (TopCat.toDeltaGenerated.obj (chaotic.obj (op ⦋1⦌))).obj := etf
  obtain ⟨q, hq⟩ := (h (op ⦋1⦌)).1.2 (ZerothHomotopy.mk e')
  obtain ⟨b, rfl⟩ := ZerothHomotopy.mk_surjective q
  have hq' : ZerothHomotopy.mk
      ((TopCat.toDeltaGenerated.map (toChaotic.app (op ⦋1⦌))).hom.hom b) =
        ZerothHomotopy.mk e' := hq
  have hj : Joined _ _ := Quotient.exact hq'
  have he := SeqSanity.eq_of_joined_discrete (Z := chaotic _⦋1⦌) (hj.map
    (DeltaGenerated.coreflectorAdjunction.counit.app (chaotic.obj (op ⦋1⦌))).hom.continuous)
  have h0 : b = true := congrFun he 0
  have h1 : b = false := congrFun he 1
  exact Bool.noConfusion (h0.symm.trans h1)

/-- In the full subcategory of the indiscrete category on `Bool` spanned by `true`, every edge has
both vertices `true`: the edge `true → false` is excluded. -/
theorem fullSubcategory_chaotic_edge
    (a : (chaotic.fullSubcategory {ZerothHomotopy.mk vt}) _⦋1⦌) : a.1 = fun _ => true := by
  funext i
  have h : ZerothHomotopy.mk _ = ZerothHomotopy.mk vt := Set.mem_singleton_iff.mp (a.2 i)
  have hj : Joined _ _ := Quotient.exact h
  exact congrFun (SeqSanity.eq_of_joined_discrete (Z := chaotic _⦋0⦌) hj) 0

/-- The mapping spaces of a full subcategory are those of the ambient category:
`Maps_{C'}(c₁, c₂) → Maps_C(c₁, c₂)` is a bijection. -/
theorem fullSubcategoryι_mapsMap_bijective (X : SimplicialObject TopCat.{u})
    (S : Set (ZerothHomotopy (X _⦋0⦌))) (x y : (X.fullSubcategory S) _⦋0⦌) :
    Function.Bijective (mapsMap (X.fullSubcategoryι S) x y) := by
  have hv : ∀ (i : Fin 1) (a : X _⦋0⦌), X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ i).op a = a :=
    fun i a => by rw [Subsingleton.elim i 0, const_eq_id, op_id, X.map_id]; rfl
  have hx : ZerothHomotopy.mk x.1 ∈ S := by simpa only [hv] using x.2 0
  have hy : ZerothHomotopy.mk y.1 ∈ S := by simpa only [hv] using y.2 0
  refine ⟨fun φ₁ φ₂ h => ?_, fun φ => ?_⟩
  · exact Subtype.ext (Prod.ext (ContinuousMap.ext fun s => Prod.ext
      (Subtype.ext (congrArg (fun φ => (φ.1.1 s).1) h))
      (Subtype.ext (congrArg (fun φ => (φ.1.1 s).2) h)))
      (Prod.ext (Subtype.ext (congrArg (fun φ => φ.1.2.1) h)) (Subsingleton.elim _ _)))
  obtain ⟨⟨γ, f, u⟩, h0, h1⟩ := φ
  have e0 : γ 0 = (X.δ 1 f, X.δ 0 f) := h0
  have e1 : γ 1 = (x.1, y.1) := h1
  have hγ : ∀ s, ZerothHomotopy.mk (γ s).1 ∈ S ∧ ZerothHomotopy.mk (γ s).2 ∈ S := fun s => by
    have p := (pathToOne s).map γ.continuous
    refine ⟨?_, ?_⟩
    · rw [ZerothHomotopy.sound (p.map continuous_fst), e1]
      exact hx
    · rw [ZerothHomotopy.sound (p.map continuous_snd), e1]
      exact hy
  have c0 : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 := by
    ext j; fin_cases j; rfl
  have c1 : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0 := by
    ext j; fin_cases j; rfl
  have v0 : ZerothHomotopy.mk (X.δ 1 f) ∈ S := by have := (hγ 0).1; rw [e0] at this; exact this
  have v1 : ZerothHomotopy.mk (X.δ 0 f) ∈ S := by have := (hγ 0).2; rw [e0] at this; exact this
  have hf : ∀ i : Fin 2, ZerothHomotopy.mk (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op f) ∈ S :=
    Fin.forall_fin_two.mpr ⟨by rw [c0]; exact v0, by rw [c1]; exact v1⟩
  let γ' : C(I, (X.fullSubcategory S) _⦋0⦌ × (X.fullSubcategory S) _⦋0⦌) :=
    ⟨fun s => (⟨(γ s).1, fun i => by simpa only [hv] using (hγ s).1⟩,
      ⟨(γ s).2, fun i => by simpa only [hv] using (hγ s).2⟩),
      ((continuous_fst.comp γ.continuous).subtype_mk _).prodMk
        ((continuous_snd.comp γ.continuous).subtype_mk _)⟩
  refine ⟨⟨(γ', ⟨f, hf⟩, u), ?_, ?_⟩, rfl⟩
  · exact Prod.ext (Subtype.ext (by have := congrArg (fun p => p.1) e0; exact this))
      (Subtype.ext (by have := congrArg (fun p => p.2) e0; exact this))
  · exact Prod.ext (Subtype.ext (by have := congrArg (fun p => p.1) e1; exact this))
      (Subtype.ext (by have := congrArg (fun p => p.2) e1; exact this))

/-- The full subcategory on all isomorphism classes is all of `C`: its inclusion is an
equivalence (every level is a homeomorphism). -/
theorem isEquivalence_fullSubcategoryι_univ (X : SimplicialObject TopCat.{u}) :
    IsEquivalence (X.fullSubcategoryι Set.univ) := by
  intro n
  have : IsIso ((X.fullSubcategoryι Set.univ).app n) :=
    ⟨⟨TopCat.ofHom ⟨fun a => ⟨a, fun _ => trivial⟩, continuous_id.subtype_mk _⟩,
      TopCat.ext fun _ => rfl, TopCat.ext fun _ => rfl⟩⟩
  exact weq_of_isIso _

/-- The full subcategory on no isomorphism class is empty: every level is empty. -/
theorem isEmpty_fullSubcategory_empty (X : SimplicialObject TopCat.{u}) (n : SimplexCategoryᵒᵖ) :
    IsEmpty ((X.fullSubcategory ∅).obj n) :=
  ⟨fun a => a.2 0⟩

/-- The identity functor is fully faithful. -/
theorem isFullyFaithful_id (X : SimplicialObject TopCat.{u}) : IsFullyFaithful (𝟙 X) :=
  fun x y => by
    have := SeqSanity.weq_id (TopCat.toDeltaGenerated.obj (X.maps x y))
    rw [← TopCat.toDeltaGenerated.map_id (X.maps x y)] at this
    exact this

/-- The functor from the discrete to the indiscrete category on `Bool` is not fully faithful:
`Maps(true, false)` is empty in the source and not in the target. -/
theorem not_isFullyFaithful_toChaotic : ¬ IsFullyFaithful toChaotic := by
  intro h
  have hpt : (chaotic.δ 1 etf, chaotic.δ 0 etf) =
      (toChaotic.app (op ⦋0⦌) bTrue, toChaotic.app (op ⦋0⦌) bFalse) :=
    Prod.ext (funext fun i => by fin_cases i; rfl) (funext fun i => by fin_cases i; rfl)
  obtain ⟨q, -⟩ := (h bTrue bFalse).1.2
    (ZerothHomotopy.mk (X := TopCat.toDeltaGenerated.obj (chaotic.maps _ _))
      (edgePt chaotic etf hpt))
  obtain ⟨φ, -⟩ := ZerothHomotopy.mk_surjective q
  exact maps_discreteBool_isEmpty.false φ

end CategoryTheory.SimplicialObject

namespace SeqSanity

/-- `d₀ s₁ = s₀ d₀` on `1`-simplices. -/
lemma δ_zero_σ_one (X : SimplicialObject TopCat.{u}) (w : X _⦋1⦌) :
    X.δ 0 (X.σ 1 w) = X.σ 0 (X.δ 0 w) :=
  ConcreteCategory.congr_hom (X.δ_comp_σ_of_le (i := 0) (j := 0) (by decide)) w

/-- `d₁ s₁ = id` on `1`-simplices. -/
lemma δ_one_σ_one (X : SimplicialObject TopCat.{u}) (w : X _⦋1⦌) :
    X.δ 1 (X.σ 1 w) = w :=
  ConcreteCategory.congr_hom (X.δ_comp_σ_self' (i := 1) (j := 1) (by simp)) w

/-- `d₂ s₁ = id` on `1`-simplices. -/
lemma δ_two_σ_one (X : SimplicialObject TopCat.{u}) (w : X _⦋1⦌) :
    X.δ 2 (X.σ 1 w) = w :=
  ConcreteCategory.congr_hom (X.δ_comp_σ_succ' (i := 1) (j := 2) (by simp)) w

/-- The point `(s₀ (c u), t ↦ (c (max u t), c (max u t)))` of `Maps(z, z)`, for a path `c` of
vertices ending at `z`: at `u = 1` it is `idPt X z`. -/
def slidePt (X : SimplicialObject TopCat.{u}) {z : X _⦋0⦌} (c : C(I, X _⦋0⦌)) (hc : c 1 = z)
    (v : I) : X.MappingSpace z z :=
  ⟨(⟨fun t => (c (pathToOne v t), c (pathToOne v t)),
      (c.continuous.comp (pathToOne v).continuous).prodMk
        (c.continuous.comp (pathToOne v).continuous)⟩, X.σ 0 (c v), PUnit.unit), by
    show (c (pathToOne v 0), c (pathToOne v 0)) = (X.δ 1 (X.σ 0 (c v)), X.δ 0 (X.σ 0 (c v)))
    rw [Path.source, δ_one_σ_zero, δ_zero_σ_zero], by
    show (c (pathToOne v 1), c (pathToOne v 1)) = (z, z)
    rw [Path.target, hc]⟩

/-- `pathToOne 0` is the identity path. -/
lemma pathToOne_zero (t : I) : pathToOne 0 t = t :=
  Subtype.ext (max_eq_right t.2.1)

/-- `pathToOne 1` is constant at `1`. -/
lemma pathToOne_one (t : I) : pathToOne 1 t = 1 :=
  Subtype.ext (max_eq_left t.2.2)

/-- The slide `slidePt X c hc 0` lies in the class of `s₀ z`. -/
lemma mk_slidePt_zero (X : SimplicialObject TopCat.{u}) {z : X _⦋0⦌} (c : C(I, X _⦋0⦌))
    (hc : c 1 = z) : ZerothHomotopy.mk (slidePt X c hc 0) = ZerothHomotopy.mk (idPt X z) := by
  have hcont : Continuous fun v : I => slidePt X c hc v := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ (Continuous.prodMk ?_ continuous_const)) _
    · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      have hm : Continuous fun r : I × I => pathToOne r.1 r.2 :=
        ((continuous_subtype_val.comp continuous_fst).max
          (continuous_subtype_val.comp continuous_snd)).subtype_mk _
      exact (c.continuous.comp hm).prodMk (c.continuous.comp hm)
    · exact (X.σ 0).hom.continuous.comp c.continuous
  have h1 : slidePt X c hc 1 = idPt X z := by
    refine Subtype.ext (Prod.ext (ContinuousMap.ext fun t => ?_) (Prod.ext ?_ rfl))
    · show (c (pathToOne 1 t), c (pathToOne 1 t)) = (X.δ 1 (X.σ 0 z), X.δ 0 (X.σ 0 z))
      rw [pathToOne_one, hc, δ_one_σ_zero, δ_zero_σ_zero]
    · show X.σ 0 (c 1) = X.σ 0 z
      rw [hc]
  exact ZerothHomotopy.sound
    { toFun := fun v => slidePt X c hc v
      continuous_toFun := hcont
      source' := rfl
      target' := h1 }

end SeqSanity

namespace CategoryTheory.SimplicialObject

open SeqSanity

/-- Left unit law: on every simplicial space `[s₀ x]` is a left unit for `Composes`. -/
theorem composes_idPt_left (X : SimplicialObject TopCat.{u}) {x y : X _⦋0⦌}
    (p : X.MappingSpace x y) : X.Composes (.mk (idPt X x)) (.mk p) (.mk p) := by
  let c : C(I, X _⦋0⦌) := ⟨fun t => (p.1.1 t).1, continuous_fst.comp p.1.1.continuous⟩
  have hc : c 1 = x := by have h := congrArg _root_.Prod.fst p.2.2; exact h
  have h0 : c 0 = X.δ 1 p.1.2.1 := by have h := congrArg _root_.Prod.fst p.2.1; exact h
  refine ⟨X.σ 0 p.1.2.1, slidePt X c hc 0, p, p, ?_, (δ_zero_σ_zero X _).symm,
    (δ_one_σ_zero X _).symm, fun t => ?_, mk_slidePt_zero X c hc, rfl, rfl⟩
  · show X.σ 0 (c 0) = _
    rw [h0, δ_two_σ_zero]
  · show c (pathToOne 0 t) = _ ∧ c (pathToOne 0 t) = _ ∧ _
    rw [pathToOne_zero]
    exact ⟨rfl, rfl, rfl⟩

/-- Right unit law: on every simplicial space `[s₀ y]` is a right unit for `Composes`. -/
theorem composes_idPt_right (X : SimplicialObject TopCat.{u}) {x y : X _⦋0⦌}
    (p : X.MappingSpace x y) : X.Composes (.mk p) (.mk (idPt X y)) (.mk p) := by
  let c : C(I, X _⦋0⦌) := ⟨fun t => (p.1.1 t).2, continuous_snd.comp p.1.1.continuous⟩
  have hc : c 1 = y := by have h := congrArg _root_.Prod.snd p.2.2; exact h
  have h0 : c 0 = X.δ 0 p.1.2.1 := by have h := congrArg _root_.Prod.snd p.2.1; exact h
  refine ⟨X.σ 1 p.1.2.1, p, slidePt X c hc 0, p, (δ_two_σ_one X _).symm, ?_,
    (δ_one_σ_one X _).symm, fun t => ?_, rfl, mk_slidePt_zero X c hc, rfl⟩
  · show X.σ 0 (c 0) = _
    rw [h0, δ_zero_σ_one]
  · show _ ∧ _ = c (pathToOne 0 t) ∧ c (pathToOne 0 t) = _
    rw [pathToOne_zero]
    exact ⟨rfl, rfl, rfl⟩

end CategoryTheory.SimplicialObject

namespace SeqSanity

/-- A simplicial set that is not Segal, as a simplicial space with discrete levels: an
`n`-simplex labels each pair `i < j` of `[n]` by a Boolean, independently (`false` on `j ≤ i`).
One object; two edges; every triple of edges bounds a `2`-simplex. -/
def edgeLabels : SimplicialObject TopCat.{0} where
  obj n := TopCat.of {g : Fin (n.unop.len + 1) → Fin (n.unop.len + 1) → Bool //
    ∀ i j, j ≤ i → g i j = false}
  map θ := TopCat.ofHom ⟨fun g => ⟨fun i j => g.1 (θ.unop.toOrderHom i) (θ.unop.toOrderHom j),
    fun _ _ h => g.2 _ _ (θ.unop.toOrderHom.monotone h)⟩, continuous_of_discreteTopology⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance (n : SimplexCategoryᵒᵖ) : DiscreteTopology (edgeLabels.obj n) :=
  inferInstanceAs (DiscreteTopology {g : Fin (n.unop.len + 1) → Fin (n.unop.len + 1) → Bool //
    ∀ i j, j ≤ i → g i j = false})

/-- The one object of `edgeLabels`. -/
def labelVertex : edgeLabels _⦋0⦌ := ⟨fun _ _ => false, fun _ _ _ => rfl⟩

/-- `edgeLabels` has one object. -/
lemma edgeLabels_vertex_eq (a : edgeLabels _⦋0⦌) : a = labelVertex := by
  refine Subtype.ext (funext fun i => funext fun j => ?_)
  fin_cases i
  fin_cases j
  exact a.2 0 0 le_rfl

/-- Any two objects of `edgeLabels` are equal. -/
lemma edgeLabels_vertex_eq' (a b : edgeLabels _⦋0⦌) : a = b :=
  (edgeLabels_vertex_eq a).trans (edgeLabels_vertex_eq b).symm

/-- The edge of `edgeLabels` with label `b`. -/
def labelEdge (b : Bool) : edgeLabels _⦋1⦌ :=
  ⟨![![false, b], ![false, false]], fun i j h => by
    fin_cases i <;> fin_cases j
    all_goals first | rfl | exact absurd h (by decide)⟩

/-- The `2`-simplex of `edgeLabels` with labels `a` on `01`, `b` on `12`, `c` on `02`. -/
def labelTri (a b c : Bool) : edgeLabels _⦋2⦌ :=
  ⟨![![false, a, c], ![false, false, b], ![false, false, false]], fun i j h => by
    fin_cases i <;> fin_cases j
    all_goals first | rfl | exact absurd h (by decide)⟩

/-- The point of `Maps(∗, ∗)` of `edgeLabels` given by the edge with label `b`. -/
def labelPt (b : Bool) : edgeLabels.MappingSpace labelVertex labelVertex :=
  edgePt edgeLabels (labelEdge b)
    (Prod.ext (edgeLabels_vertex_eq _) (edgeLabels_vertex_eq _))

/-- Faces of `labelTri`. -/
lemma labelTri_faces (a b c : Bool) :
    edgeLabels.δ 2 (labelTri a b c) = labelEdge a ∧ edgeLabels.δ 0 (labelTri a b c) = labelEdge b ∧
      edgeLabels.δ 1 (labelTri a b c) = labelEdge c := by
  refine ⟨Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩
  all_goals exact funext fun i => funext fun j => by fin_cases i <;> fin_cases j <;> rfl

/-- Every triple of labels composes in `edgeLabels`. -/
lemma composes_labelPt (a b c : Bool) :
    edgeLabels.Composes (.mk (labelPt a)) (.mk (labelPt b)) (.mk (labelPt c)) :=
  ⟨labelTri a b c, labelPt a, labelPt b, labelPt c, (labelTri_faces a b c).1.symm,
    (labelTri_faces a b c).2.1.symm, (labelTri_faces a b c).2.2.symm,
    fun _ => ⟨edgeLabels_vertex_eq' _ _, edgeLabels_vertex_eq' _ _, edgeLabels_vertex_eq' _ _⟩,
    rfl, rfl, rfl⟩

/-- The identity of the one object of `edgeLabels` is the edge with label `false`. -/
lemma idPt_edgeLabels : idPt edgeLabels labelVertex = labelPt false := by
  refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ rfl))
  · exact ContinuousMap.ext fun _ =>
      Prod.ext (edgeLabels_vertex_eq' _ _) (edgeLabels_vertex_eq' _ _)
  · exact Subtype.ext (funext fun i => funext fun j => by fin_cases i <;> fin_cases j <;> rfl)

/-- Points of `Maps(∗, ∗)` of `edgeLabels` in one class have the same edge. -/
lemma edge_eq_of_mk_eq {p q : edgeLabels.MappingSpace labelVertex labelVertex}
    (h : ZerothHomotopy.mk p = ZerothHomotopy.mk q) : p.1.2.1 = q.1.2.1 := by
  obtain ⟨γ⟩ := Quotient.exact h
  have := maps_eq_of_discrete edgeLabels ⟨γ, γ.continuous⟩ 0 1
  simpa only [ContinuousMap.coe_mk, Path.source, Path.target] using congrArg (·.1.2.1) this

/-- The labels `true` and `false` give different classes. -/
lemma labelPt_true_ne : (ZerothHomotopy.mk (labelPt true)) ≠ ZerothHomotopy.mk (labelPt false) :=
  fun h => by
    have := congrArg (fun e : edgeLabels _⦋1⦌ => e.1 0 1) (edge_eq_of_mk_eq h)
    exact Bool.noConfusion this

end SeqSanity

namespace CategoryTheory.SimplicialObject

open SeqSanity

/-- On an arbitrary simplicial space `Composes` need not be single-valued: in `edgeLabels` one
class composed with itself has two different composites. -/
theorem composes_not_functional : ∃ (X : SimplicialObject TopCat.{0}) (x : X _⦋0⦌)
    (a c c' : ZerothHomotopy (X.MappingSpace x x)),
    X.Composes a a c ∧ X.Composes a a c' ∧ c ≠ c' :=
  ⟨edgeLabels, labelVertex, .mk (labelPt true), .mk (labelPt true), .mk (labelPt false),
    composes_labelPt _ _ _, composes_labelPt _ _ _, labelPt_true_ne⟩

/-- On an arbitrary simplicial space `IsIsoMap` is invertibility for a relation only: there is a
simplicial space with a point `φ ∈ Maps(x, x)` that is an isomorphism and idempotent (`[φ] ∘ [φ] = [φ]`)
and yet not in the class of the identity `s₀ x` (in a category an idempotent isomorphism is an
identity). -/
theorem isIsoMap_idempotent_ne_id : ∃ (X : SimplicialObject TopCat.{0}) (x : X _⦋0⦌)
    (φ : X.MappingSpace x x), X.IsIsoMap φ ∧ X.Composes (.mk φ) (.mk φ) (.mk φ) ∧
      ¬ X.IsClassOf (X.σ 0 x) (.mk φ) := by
  refine ⟨edgeLabels, labelVertex, labelPt true, ⟨.mk (labelPt true), .mk (labelPt false),
    .mk (labelPt false), ?_, ?_, composes_labelPt _ _ _, composes_labelPt _ _ _⟩,
    composes_labelPt _ _ _, fun ⟨h, he⟩ => labelPt_true_ne ?_⟩
  · exact ⟨Prod.ext (edgeLabels_vertex_eq _) (edgeLabels_vertex_eq _),
      (congrArg ZerothHomotopy.mk idPt_edgeLabels :)⟩
  · exact ⟨Prod.ext (edgeLabels_vertex_eq _) (edgeLabels_vertex_eq _),
      (congrArg ZerothHomotopy.mk idPt_edgeLabels :)⟩
  · rw [← he]
    exact congrArg ZerothHomotopy.mk idPt_edgeLabels

end CategoryTheory.SimplicialObject

namespace CategoryTheory.SimplicialObject

open SeqSanity

/-- A fully faithful functor to an ordinary category has an ordinary source: full faithfulness
sees all homotopy groups of the mapping spaces, not only their components. -/
theorem isOrdinary_of_isFullyFaithful {X Y : SimplicialObject TopCat.{u}} (F : X ⟶ Y)
    (hF : IsFullyFaithful F) (hY : Y.IsOrdinary) : X.IsOrdinary := fun x y φ n => by
  let f := mapsMap F x y
  let φ' : DeltaGeneratedSpace.of (Y := X.maps x y) :=
    (Topology.WithGeneratedByTopology.equiv (X := fun n : ℕ => Fin n → ℝ)).symm φ
  let ψ' : DeltaGeneratedSpace.of (Y := Y.maps (F.app _ x) (F.app _ y)) :=
    (Topology.WithGeneratedByTopology.equiv (X := fun n : ℕ => Fin n → ℝ)).symm (f φ)
  have hψ : Subsingleton (HomotopyGroup.Pi (n + 1) (DeltaGeneratedSpace.of
      (Y := Y.maps (F.app _ x) (F.app _ y))) ψ') :=
    @Function.Injective.subsingleton _ _ _
      (DeltaGeneratedSpace.isWeakHomotopyEquiv_counitMap.2 (n + 1) ψ').1 (hY _ _ (f φ) n)
  have hφ : Subsingleton (HomotopyGroup.Pi (n + 1) (DeltaGeneratedSpace.of
      (Y := X.maps x y)) φ') :=
    @Function.Injective.subsingleton _ _ _ ((hF x y).2 (n + 1) φ').1 hψ
  exact @Function.Surjective.subsingleton _ _ _ hφ
    (DeltaGeneratedSpace.isWeakHomotopyEquiv_counitMap.2 (n + 1) φ').2

/-- The functor from the nerve of the circle to the discrete category on `Bool`, at `true`, is
bijective on components of mapping spaces and not fully faithful. -/
theorem not_isFullyFaithful_circleNerve (F : circleNerve ⟶ discreteBool) : ¬ IsFullyFaithful F :=
  fun h => not_isOrdinary_circleNerve (isOrdinary_of_isFullyFaithful F h (isOrdinary_of_discrete _))

end CategoryTheory.SimplicialObject

namespace SeqSanity

/-- The functor from the nerve of the circle to the point `true` of `discreteBool`. -/
def circleToTrue : circleNerve ⟶ discreteBool where
  app _ := TopCat.ofHom (ContinuousMap.const _ true)
  naturality _ _ _ := rfl

end SeqSanity

namespace CategoryTheory.SimplicialObject

open SeqSanity

/-- Collapsing the circle in the mapping space is not fully faithful, though it is bijective on
components. -/
theorem not_isFullyFaithful_circleToTrue : ¬ IsFullyFaithful circleToTrue :=
  not_isFullyFaithful_circleNerve _

end CategoryTheory.SimplicialObject

namespace SeqSanity

/-- The nerve of a monoid, with discrete levels. -/
abbrev monoidNerve (M : Type) [Monoid M] : SimplicialObject TopCat.{0} :=
  nerve (SingleObj M) ⋙ TopCat.discrete

instance (M : Type) [Monoid M] (n : SimplexCategoryᵒᵖ) : DiscreteTopology ((monoidNerve M).obj n) :=
  inferInstanceAs (DiscreteTopology (TopCat.discrete.obj _))

/-- The object of the nerve of a monoid. -/
def monoidVertex (M : Type) [Monoid M] : (monoidNerve M) _⦋0⦌ :=
  ComposableArrows.mk₀ (SingleObj.star M)

/-- The nerve of a monoid has one object. -/
instance (M : Type) [Monoid M] : Subsingleton ((monoidNerve M) _⦋0⦌) :=
  ⟨fun _ _ => ComposableArrows.ext₀ (Subsingleton.elim (α := Quiver.SingleObj M) _ _)⟩

/-- An element of a monoid as an edge of the nerve. -/
def monoidEdge {M : Type} [Monoid M] (m : M) : (monoidNerve M) _⦋1⦌ :=
  (ComposableArrows.mk₁ (show SingleObj.star M ⟶ SingleObj.star M from m) :
    ComposableArrows (SingleObj M) 1)

/-- An element of a monoid as a morphism of its nerve. -/
def monoidPt {M : Type} [Monoid M] (m : M) :
    (monoidNerve M).MappingSpace (monoidVertex M) (monoidVertex M) :=
  edgePt (monoidNerve M) (monoidEdge m) (Subsingleton.elim _ _)

/-- Classes of morphisms of the nerve of a monoid have one edge. -/
lemma monoid_edge_eq {M : Type} [Monoid M] {x y : (monoidNerve M) _⦋0⦌}
    {p q : (monoidNerve M).MappingSpace x y} (h : ZerothHomotopy.mk p = ZerothHomotopy.mk q) :
    p.1.2.1 = q.1.2.1 := by
  obtain ⟨γ⟩ := Quotient.exact h
  simpa only [ContinuousMap.coe_mk, Path.source, Path.target] using
    congrArg (·.1.2.1) (maps_eq_of_discrete (monoidNerve M) ⟨γ, γ.continuous⟩ 0 1)

/-- The element of an edge of the nerve of a monoid. -/
def edgeElem {M : Type} [Monoid M] (e : (monoidNerve M) _⦋1⦌) : M :=
  (e : ComposableArrows (SingleObj M) 1).map' 0 1

/-- The long edge of a triangle is the product of the two short ones. -/
lemma edgeElem_δ_one {M : Type} [Monoid M] (s : (monoidNerve M) _⦋2⦌) :
    edgeElem ((monoidNerve M).δ 1 s) =
      edgeElem ((monoidNerve M).δ 0 s) * edgeElem ((monoidNerve M).δ 2 s) :=
  (s : ComposableArrows (SingleObj M) 2).map'_comp 0 1 2

/-- Two elements with product one give a composite to the identity. -/
lemma composes_monoidPt {M : Type} [Monoid M] {m k : M} (h : k * m = 1) :
    (monoidNerve M).Composes (.mk (monoidPt m)) (.mk (monoidPt k))
      (.mk (idPt (monoidNerve M) (monoidVertex M))) :=
  ⟨(ComposableArrows.mk₂ (show SingleObj.star M ⟶ SingleObj.star M from m)
      (show SingleObj.star M ⟶ SingleObj.star M from k) : ComposableArrows (SingleObj M) 2),
    monoidPt m, monoidPt k, idPt _ _,
    ComposableArrows.ext₁ rfl rfl (by
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl),
    ComposableArrows.ext₁ rfl rfl (by
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl),
    ComposableArrows.ext₁ rfl rfl (by
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      exact h.symm),
    fun _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, rfl, rfl, rfl⟩

end SeqSanity

namespace CategoryTheory.SimplicialObject

open SeqSanity

/-- In the nerve of a monoid the isomorphisms are the units, so a one-sided inverse is not
enough. -/
theorem isIsoMap_monoidPt_iff {M : Type} [Monoid M] (m : M) :
    (monoidNerve M).IsIsoMap (monoidPt m) ↔ IsUnit m := by
  constructor
  · rintro ⟨b, ex, ey, ⟨_, hex⟩, ⟨_, hey⟩, ⟨s, p, q, r, hp, hq, hr, -, hpa, hqb, hrc⟩,
      ⟨s', p', q', r', hp', hq', hr', -, hpa', hqb', hrc'⟩⟩
    refine ⟨⟨m, edgeElem q.1.2.1, ?_, ?_⟩, rfl⟩
    · have e := edgeElem_δ_one s'
      rw [← hp', ← hq', ← hr', monoid_edge_eq (hrc'.trans hey.symm),
        monoid_edge_eq hqb', monoid_edge_eq (hpa'.trans hqb.symm)] at e
      exact e.symm
    · have e := edgeElem_δ_one s
      rw [← hp, ← hq, ← hr, monoid_edge_eq (hrc.trans hex.symm), monoid_edge_eq hpa] at e
      exact e.symm
  · rintro ⟨u, rfl⟩
    exact ⟨.mk (monoidPt ↑u⁻¹), _, _, ⟨_, rfl⟩, ⟨_, rfl⟩, composes_monoidPt u.inv_mul,
      composes_monoidPt u.mul_inv⟩

/-- Doubling of natural numbers has a one-sided inverse, halving, and is no isomorphism. -/
theorem not_isIsoMap_double :
    ¬ (monoidNerve (Function.End ℕ)).IsIsoMap (monoidPt (M := Function.End ℕ) (fun n => 2 * n)) :=
  fun h => by
    obtain ⟨v, hv⟩ := ((isIsoMap_monoidPt_iff _).1 h).exists_right_inv
    have h1 : 2 * v 1 = 1 := congrFun hv 1
    omega

end CategoryTheory.SimplicialObject
