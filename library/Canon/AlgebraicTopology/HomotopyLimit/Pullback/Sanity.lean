import Canon.AlgebraicTopology.HomotopyLimit.Pullback
import Canon.Topology.Homotopy.Basic
import Mathlib.Topology.Path

universe w u v u₁ v₁ u₂

open CategoryTheory Limits MonoidalCategory unitInterval Topology.Homotopy

namespace ContinuousMap

section MappingPathSpace

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]

/-- Every test diagram `(Y, f, h)` for the covering homotopy property of `p` factors through
`N p` by a unique map `g : Y → N p`. -/
theorem MappingPathSpace.existsUnique_lift (p : C(E, B)) {Y : Type u₁} [TopologicalSpace Y]
    (f : C(Y, E)) (h : C(Y × I, B)) (hh : ∀ y, h (y, 0) = p (f y)) :
    ∃! g : C(Y, p.MappingPathSpace), (MappingPathSpace.fst p).comp g = f ∧
      (MappingPathSpace.homotopy p).comp (g.prodMap (ContinuousMap.id I)) = h := by
  refine ⟨MappingPathSpace.lift p f h hh, ⟨ext fun _ ↦ rfl, ext fun _ ↦ rfl⟩, ?_⟩
  rintro g ⟨h₁, h₂⟩
  ext y : 1
  exact Subtype.ext (Prod.ext (DFunLike.congr_fun h₁ y)
    (ext fun t ↦ DFunLike.congr_fun h₂ (y, t)))

/-- The projection `N p → E` is a homotopy equivalence, with inverse `e ↦ (e, const (p e))`. -/
theorem MappingPathSpace.isHomotopyEquiv_fst (p : C(E, B)) :
    (MappingPathSpace.fst p).IsHomotopyEquiv := by
  let g : C(E, p.MappingPathSpace) :=
    MappingPathSpace.lift p (.id E) (p.comp ContinuousMap.fst) fun _ ↦ rfl
  have hmul : Continuous fun z : (I × p.MappingPathSpace) × I ↦
      (⟨(z.1.1 : ℝ) * z.2, mul_mem z.1.1.2 z.2.2⟩ : I) := by
    fun_prop
  let Φ : C((I × p.MappingPathSpace) × I, B) :=
    ⟨fun z ↦ z.1.2.1.2 ⟨(z.1.1 : ℝ) * z.2, mul_mem z.1.1.2 z.2.2⟩, continuous_eval.comp
      ((continuous_snd.comp (continuous_subtype_val.comp
        (continuous_snd.comp continuous_fst))).prodMk hmul)⟩
  have h0 : ∀ t : I, (⟨(t : ℝ) * (0 : I), mul_mem t.2 (0 : I).2⟩ : I) = 0 :=
    fun t ↦ Subtype.ext (mul_zero _)
  have hprop : ∀ z : I × p.MappingPathSpace, Φ.curry z 0 = p z.2.1.1 := fun z ↦ by
    change z.2.1.2 _ = _
    rw [h0]
    exact z.2.2
  let H : C(I × p.MappingPathSpace, p.MappingPathSpace) :=
    ⟨fun z ↦ ⟨(z.2.1.1, Φ.curry z), hprop z⟩, ((continuous_fst.comp (continuous_subtype_val.comp
      continuous_snd)).prodMk Φ.curry.continuous).subtype_mk hprop⟩
  refine ⟨g, ⟨{ toContinuousMap := H
                map_zero_left := fun x ↦ Subtype.ext (Prod.ext rfl (ext fun s ↦ ?_))
                map_one_left := fun x ↦ Subtype.ext (Prod.ext rfl (ext fun s ↦ ?_)) }⟩,
    ContinuousMap.Homotopic.refl _⟩
  · change x.1.2 _ = p x.1.1
    rw [show (⟨((0 : I) : ℝ) * s, mul_mem (0 : I).2 s.2⟩ : I) = 0 from Subtype.ext (zero_mul _)]
    exact x.2
  · change x.1.2 _ = x.1.2 s
    rw [show (⟨((1 : I) : ℝ) * s, mul_mem (1 : I).2 s.2⟩ : I) = s from Subtype.ext (one_mul _)]

/-- Over a point, the mapping path space of `E → ∗` is homeomorphic to `E`. -/
def mappingPathSpaceOverPoint (E : Type u) [TopologicalSpace E] :
    (ContinuousMap.const E PUnit.unit : C(E, PUnit.{1})).MappingPathSpace ≃ₜ E where
  toFun := MappingPathSpace.fst _
  invFun e := ⟨(e, .const I PUnit.unit), rfl⟩
  left_inv _ := Subtype.ext (Prod.ext rfl (ext fun _ ↦ rfl))
  right_inv _ := rfl
  continuous_toFun := (MappingPathSpace.fst _).continuous
  continuous_invFun := (continuous_id.prodMk continuous_const).subtype_mk _

end MappingPathSpace

section HomotopyPullback

/-- Two distinct points of `I`: the inclusions of `0` and `1`. -/
def pt₀ : C(PUnit.{1}, I) := .const _ 0

/-- See `pt₀`. -/
def pt₁ : C(PUnit.{1}, I) := .const _ 1

/-- The homotopy pullback of `∗ → I ← ∗` at the two endpoints is nonempty (it contains the
identity path), although the ordinary pullback is empty. -/
theorem homotopyPullback_endpoints_nonempty : Nonempty (HomotopyPullback pt₀ pt₁) :=
  ⟨⟨(ContinuousMap.id I, PUnit.unit, PUnit.unit), rfl, rfl⟩⟩

/-- The homotopy pullback of `∗ → Bool ← ∗` at two different points of the discrete space `Bool`
is empty: there is no path between them. -/
theorem homotopyPullback_bool_isEmpty :
    IsEmpty (HomotopyPullback (.const PUnit.{1} true : C(PUnit.{1}, Bool))
      (.const PUnit.{1} false : C(PUnit.{1}, Bool))) := by
  refine ⟨fun x ↦ ?_⟩
  have h := PreconnectedSpace.constant inferInstance x.1.1.continuous (x := 0) (y := 1)
  rw [x.2.1, x.2.2] at h
  exact Bool.noConfusion h

/-- Over a point, the homotopy pullback of `Y → ∗ ← Z` is homeomorphic to `Y × Z`. -/
def homotopyPullbackOverPoint (Y : Type u) (Z : Type v) [TopologicalSpace Y]
    [TopologicalSpace Z] :
    HomotopyPullback (.const Y PUnit.unit : C(Y, PUnit.{1})) (.const Z PUnit.unit) ≃ₜ Y × Z where
  toFun x := x.1.2
  invFun yz := ⟨(.const I PUnit.unit, yz), rfl, rfl⟩
  left_inv _ := Subtype.ext (Prod.ext (ext fun _ ↦ rfl) rfl)
  right_inv _ := rfl
  continuous_toFun := continuous_snd.comp continuous_subtype_val
  continuous_invFun := (continuous_const.prodMk continuous_id).subtype_mk _

variable {X : Type u} {Y : Type v} {Z : Type u₁} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]

/-- The homotopy pullback of two points `x₀, x₁ : ∗ → X` is the space of paths in `X` from `x₀`
to `x₁`, with its compact-open topology; for `x₀ = x₁` this is the loop space of `X` at `x₀`. -/
def homotopyPullbackPointsHomeoPath (x₀ x₁ : X) :
    HomotopyPullback (.const PUnit.{1} x₀ : C(PUnit.{1}, X)) (.const PUnit.{1} x₁) ≃ₜ
      Path x₀ x₁ where
  toFun t := ⟨t.1.1, t.2.1, t.2.2⟩
  invFun γ := ⟨(γ.toContinuousMap, PUnit.unit, PUnit.unit), γ.source, γ.target⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_rng.2 (continuous_fst.comp continuous_subtype_val)
  continuous_invFun := (continuous_induced_dom.prodMk continuous_const).subtype_mk _

/-- The homotopy pullback of the identity of `X` along itself is the free path space `X^I`:
a point is a path together with its two end points. -/
def homotopyPullbackIdHomeoPathSpace (X : Type u) [TopologicalSpace X] :
    HomotopyPullback (ContinuousMap.id X) (ContinuousMap.id X) ≃ₜ C(I, X) where
  toFun t := t.1.1
  invFun f := ⟨(f, f 0, f 1), rfl, rfl⟩
  left_inv t := Subtype.ext (Prod.ext rfl (Prod.ext t.2.1 t.2.2))
  right_inv _ := rfl
  continuous_toFun := continuous_fst.comp continuous_subtype_val
  continuous_invFun := (continuous_id.prodMk
    ((continuous_eval_const (0 : I)).prodMk (continuous_eval_const (1 : I)))).subtype_mk _

/-- The homotopy pullback of `p : Y → X` along the identity of `X` is the mapping path space
of `p`: the end point of the path carries no further datum. -/
def homotopyPullbackIdRightHomeoMappingPathSpace (p : C(Y, X)) :
    HomotopyPullback p (ContinuousMap.id X) ≃ₜ p.MappingPathSpace where
  toFun t := ⟨(t.1.2.1, t.1.1), t.2.1⟩
  invFun s := ⟨(s.1.2, s.1.1, s.1.2 1), s.2, rfl⟩
  left_inv t := Subtype.ext (Prod.ext rfl (Prod.ext rfl t.2.2))
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous fun s : p.MappingPathSpace => s.1.2 := by fun_prop
    have h2 : Continuous fun s : p.MappingPathSpace => s.1.1 := by fun_prop
    exact h1.prodMk (h2.prodMk ((continuous_eval_const (1 : I)).comp h1))

/-- The universal property of the homotopy pullback: maps `g : T → P` into it correspond to
triples of a map `a : T → Y`, a map `b : T → Z` and a homotopy `H` from `p ∘ a` to `q ∘ b`:
the components of `g t` are `a t` and `b t`, and its path is `s ↦ H (s, t)`. -/
theorem homotopyPullback_existsUnique_lift (p : C(Y, X)) (q : C(Z, X)) {T : Type u₂}
    [TopologicalSpace T] (a : C(T, Y)) (b : C(T, Z)) (H : (p.comp a).Homotopy (q.comp b)) :
    ∃! g : C(T, HomotopyPullback p q), (∀ t, (g t).1.2.1 = a t) ∧ (∀ t, (g t).1.2.2 = b t) ∧
      ∀ t s, (g t).1.1 s = H (s, t) := by
  let P : C(T, C(I, X)) := (H.toContinuousMap.comp ContinuousMap.prodSwap).curry
  refine ⟨⟨fun t ↦ ⟨(P t, a t, b t), H.map_zero_left t, H.map_one_left t⟩,
    (P.continuous.prodMk (a.continuous.prodMk b.continuous)).subtype_mk _⟩,
    ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩, ?_⟩
  rintro g ⟨h₁, h₂, h₃⟩
  ext t : 1
  exact Subtype.ext (Prod.ext (ext fun s ↦ h₃ t s) (Prod.ext (h₁ t) (h₂ t)))

/-- Conversely, every map into the homotopy pullback gives a homotopy from `p ∘ a` to `q ∘ b`,
where `a` and `b` are its two components: the square of the homotopy pullback commutes up to
the homotopy given by the paths, which runs from the side of `p` to the side of `q`. -/
theorem homotopyPullback_exists_homotopy (p : C(Y, X)) (q : C(Z, X)) {T : Type u₂}
    [TopologicalSpace T] (g : C(T, HomotopyPullback p q)) :
    ∃ H : (p.comp ⟨fun t ↦ (g t).1.2.1, by fun_prop⟩).Homotopy
        (q.comp ⟨fun t ↦ (g t).1.2.2, by fun_prop⟩),
      ∀ t s, H (s, t) = (g t).1.1 s := by
  have hc : Continuous fun z : I × T ↦ (g z.2).1.1 z.1 :=
    continuous_eval.comp ((continuous_fst.comp (continuous_subtype_val.comp
      (g.continuous.comp continuous_snd))).prodMk continuous_fst)
  exact ⟨{ toFun := fun z ↦ (g z.2).1.1 z.1
           continuous_toFun := hc
           map_zero_left := fun t ↦ (g t).2.1
           map_one_left := fun t ↦ (g t).2.2 }, fun _ _ ↦ rfl⟩

/-- The strict pullback maps to the homotopy pullback by constant paths. -/
def pullbackToHomotopyPullback (p : C(Y, X)) (q : C(Z, X)) :
    C({yz : Y × Z // p yz.1 = q yz.2}, HomotopyPullback p q) where
  toFun yz := ⟨(.const I (p yz.1.1), yz.1), rfl, yz.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.prodMk ?_ continuous_subtype_val
    exact (ContinuousMap.continuous_const').comp
      (p.continuous.comp (continuous_fst.comp continuous_subtype_val))

/-- The comparison map from the strict pullback is injective, and composing it with the
projection to `Y × Z` gives back the inclusion of the strict pullback. -/
theorem pullbackToHomotopyPullback_injective (p : C(Y, X)) (q : C(Z, X)) :
    Function.Injective (pullbackToHomotopyPullback p q) ∧
      ∀ yz, (pullbackToHomotopyPullback p q yz).1.2 = yz.1 :=
  ⟨fun _ _ h => Subtype.ext (congrArg (fun t : HomotopyPullback p q => t.1.2) h), fun _ => rfl⟩

end HomotopyPullback

section QuasiFibration

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]

/-- A map of triples into a discrete space is constant at the basepoint. -/
theorem relGenLoop_discrete_eq [DiscreteTopology E] {n : ℕ} {A : Set E} {e : E}
    (f : RelGenLoop n E A e) (y : Fin (n + 1) → I) : f.1 y = e := by
  have hJ : (fun _ ↦ 1 : Fin (n + 1) → I) ∈ Cube.jBoundary n := Or.inl rfl
  rw [PreconnectedSpace.constant inferInstance f.1.continuous (y := fun _ ↦ 1)]
  exact f.2.2 hJ

/-- A surjection from a discrete space onto a space with at most one point is a quasi-fibration
(for instance `S⁰ → ∗`, whose fibre is disconnected). -/
theorem isQuasiFibration_of_discrete [DiscreteTopology E] [Subsingleton B] (p : C(E, B))
    (hp : Function.Surjective p) : p.IsQuasiFibration := by
  refine ⟨hp, fun e b _ ↦ ⟨e, Subsingleton.elim _ _, Joined.refl e⟩,
    fun e n ↦ ⟨fun γ ↦ ?_, fun f g _ ↦ ?_⟩⟩
  · refine ⟨⟨.const _ e, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩, ?_⟩
    rw [GenLoop.ext (RelGenLoop.map p _) γ fun _ ↦ Subsingleton.elim _ _]
  · have hfg : f = g := Subtype.ext (ext fun y ↦ by
      rw [relGenLoop_discrete_eq f y, relGenLoop_discrete_eq g y])
    rw [hfg]
    exact ContinuousMap.HomotopicWith.refl _ g.2

/-- `S⁰ → ∗` (`Bool → PUnit`) is a quasi-fibration. -/
theorem isQuasiFibration_bool_punit :
    (ContinuousMap.const Bool PUnit.unit : C(Bool, PUnit.{1})).IsQuasiFibration :=
  isQuasiFibration_of_discrete _ fun _ ↦ ⟨true, rfl⟩

/-- A map that is not onto is not a quasi-fibration: `∅ → ∗`. -/
theorem not_isQuasiFibration_empty :
    ¬ (⟨Empty.elim, continuous_of_discreteTopology⟩ : C(Empty, PUnit.{1})).IsQuasiFibration :=
  fun h ↦ (h.1 PUnit.unit).elim fun x _ ↦ x.elim

/-- `Bool` with the indiscrete topology. -/
def IndiscreteBool : Type := Bool

instance : TopologicalSpace IndiscreteBool := ⊤

/-- The identity `Bool → Bool`, from the discrete to the indiscrete topology. -/
def idDiscreteIndiscrete : C(Bool, IndiscreteBool) := ⟨fun b ↦ b, continuous_of_discreteTopology⟩

/-- `id : Bool (discrete) → Bool (indiscrete)` is onto, but not a quasi-fibration: the base is
path-connected and the total space is discrete, so `π₀`-exactness fails (its fibre is a point,
its homotopy fibre has two path components). -/
theorem not_isQuasiFibration_idDiscreteIndiscrete : ¬ idDiscreteIndiscrete.IsQuasiFibration := by
  rintro ⟨-, h, -⟩
  have hj : Joined (idDiscreteIndiscrete true) (false : IndiscreteBool) :=
    ⟨{ toFun := fun t ↦ if t = 0 then true else false
       continuous_toFun := continuous_top
       source' := if_pos rfl
       target' := if_neg one_ne_zero }⟩
  obtain ⟨e', he', γ⟩ := h true false hj
  have hc := PreconnectedSpace.constant inferInstance γ.somePath.continuous (x := 0) (y := 1)
  rw [γ.somePath.source, γ.somePath.target] at hc
  exact Bool.noConfusion (hc.trans he')

/-- The empty subset of the base is distinguished for every map. -/
theorem isDistinguished_empty (p : C(E, B)) : p.IsDistinguished ∅ :=
  ⟨fun b ↦ b.2.elim, fun e ↦ e.2.elim, fun e ↦ e.2.elim⟩

/-- For `S⁰ → ∗`, the whole base is distinguished. -/
theorem isDistinguished_univ_bool_punit :
    (ContinuousMap.const Bool PUnit.unit : C(Bool, PUnit.{1})).IsDistinguished Set.univ :=
  isQuasiFibration_of_discrete _ fun _ ↦ ⟨⟨true, trivial⟩, Subsingleton.elim _ _⟩

/-- For `∅ → ∗`, the whole base is not distinguished. -/
theorem not_isDistinguished_univ_empty :
    ¬ (⟨Empty.elim, continuous_of_discreteTopology⟩ : C(Empty, PUnit.{1})).IsDistinguished
      Set.univ :=
  fun h ↦ (h.1 ⟨PUnit.unit, trivial⟩).elim fun x _ ↦ x.1.elim

/-- `p_*` respects classes: a homotopy of maps of triples `(Iⁿ⁺¹, ∂Iⁿ⁺¹, J) → (E, p⁻¹(b), e)`
through such maps goes under `p` to a homotopy rel `∂Iⁿ⁺¹` of the images in `Ω^ (Fin (n+1)) B b`. -/
theorem relGenLoop_map_homotopic (p : C(E, B)) {n : ℕ} {b : B} {e : E}
    {f g : RelGenLoop n E (p ⁻¹' {b}) e} (h : RelGenLoop.Homotopic f g) :
    GenLoop.Homotopic (RelGenLoop.map p f) (RelGenLoop.map p g) := by
  obtain ⟨F⟩ := h
  refine ⟨{ toHomotopy := (ContinuousMap.Homotopy.refl p).comp F.toHomotopy
            prop' := fun t y hy ↦ ?_ }⟩
  have h₁ : p (F (t, y)) = b := (F.prop t).1 hy
  have h₂ : p (f.1 y) = b := f.2.1 hy
  exact h₁.trans h₂.symm

/-- `RelGenLoop.map p` descends to a map `p_* : πₙ₊₁(E, p⁻¹(b), e) → πₙ₊₁(B, b)` on classes,
`[f] ↦ [p ∘ f]`. -/
theorem exists_relGenLoop_map_on_classes (p : C(E, B)) (n : ℕ) (b : B) (e : E) :
    ∃ φ : Quot (@RelGenLoop.Homotopic E _ n (p ⁻¹' {b}) e) → HomotopyGroup (Fin (n + 1)) B b,
      ∀ f, φ (Quot.mk _ f) = Quotient.mk (GenLoop.Homotopic.setoid _ b) (RelGenLoop.map p f) :=
  ⟨Quot.lift (fun f ↦ Quotient.mk (GenLoop.Homotopic.setoid _ b) (RelGenLoop.map p f))
    fun _ _ h ↦ Quotient.sound (relGenLoop_map_homotopic p h), fun _ ↦ rfl⟩

end QuasiFibration

end ContinuousMap

namespace CategoryTheory

section KernelPair

variable {C : Type u} [Category.{v} C] {a b : C}

/-- The kernel pair of `f` is the diagonal pair `(1_a, 1_a)` exactly when `f` is a mono. -/
theorem isKernelPair_id_id_iff_mono (f : a ⟶ b) : IsKernelPair f (𝟙 a) (𝟙 a) ↔ Mono f :=
  ⟨fun h ↦ h.mono_of_isIso_fst, fun _ ↦ IsKernelPair.id_of_mono f⟩

/-- In `Type`, `(𝟙, 𝟙)` is not a kernel pair of the non-injective `Bool → PUnit`. -/
theorem not_isKernelPair_id_id_bool_punit :
    ¬ IsKernelPair (TypeCat.ofHom fun _ : Bool ↦ PUnit.unit.{1}) (𝟙 _) (𝟙 _) :=
  fun h ↦ Bool.noConfusion ((mono_iff_injective _).1 ((isKernelPair_id_id_iff_mono _).1 h)
    (a₁ := true) (a₂ := false) rfl)

end KernelPair

namespace Enriched

variable {M : Type u₂} [Category.{v₁} M] [EnrichedOrdinaryCategory TopCat.{w} M]

/-- The structure map `φ_f : N_f → X` has a section (constant paths), built from the cotensor
property of `Y^I`. -/
theorem exists_section_mappingPathSpaceFst {X Y P : M} (f : X ⟶ Y)
    (ε : TopCat.of (ULift.{w} I) ⟶ (P ⟶[TopCat.{w}] Y))
    (hε : IsCotensor (TopCat.of (ULift.{w} I)) Y P ε) [HasPullback f (pathEval ε 0)] :
    ∃ k : X ⟶ mappingPathSpace f ε hε, k ≫ mappingPathSpaceFst f ε hε = 𝟙 X := by
  obtain ⟨g, hg, -⟩ := hε (𝟙_ TopCat.{w}) Y
    (SemiCartesianMonoidalCategory.toUnit _ ≫ eId TopCat.{w} Y)
  have key : ∀ q : 𝟙_ TopCat.{w} ⟶ TopCat.of (ULift.{w} I),
      (λ_ _).inv ≫ (g ⊗ₘ (q ≫ ε)) ≫ eComp TopCat.{w} Y P Y = eId TopCat.{w} Y := by
    intro q
    rw [show g ⊗ₘ (q ≫ ε) = (𝟙 _ ⊗ₘ q) ≫ (g ⊗ₘ ε) by
        rw [tensorHom_comp_tensorHom, Category.id_comp],
      Category.assoc, hg, ← Category.assoc, ← Category.assoc,
      SemiCartesianMonoidalCategory.toUnit_unique
        (((λ_ _).inv ≫ (𝟙 _ ⊗ₘ q)) ≫ SemiCartesianMonoidalCategory.toUnit _) (𝟙 _),
      Category.id_comp]
  let s : Y ⟶ P := (eHomEquiv TopCat.{w}).symm g
  have hs : s ≫ pathEval ε 0 = 𝟙 Y := by
    apply (eHomEquiv TopCat.{w}).injective
    rw [eHomEquiv_comp, eHomEquiv_id]
    simp only [s, pathEval, Equiv.apply_symm_apply]
    exact key _
  exact ⟨pullback.lift (𝟙 X) (f ≫ s) (by rw [Category.assoc, hs, Category.comp_id,
    Category.id_comp]), pullback.lift_fst _ _ _⟩

/-- For an isomorphism `f`, the structure map `χ_f : N_f → Y^I` is an isomorphism. -/
theorem isIso_mappingPathSpaceSnd_of_isIso {X Y P : M} (f : X ⟶ Y) [IsIso f]
    (ε : TopCat.of (ULift.{w} I) ⟶ (P ⟶[TopCat.{w}] Y))
    (hε : IsCotensor (TopCat.of (ULift.{w} I)) Y P ε) [HasPullback f (pathEval ε 0)] :
    IsIso (mappingPathSpaceSnd f ε hε) :=
  inferInstance

end Enriched

end CategoryTheory
