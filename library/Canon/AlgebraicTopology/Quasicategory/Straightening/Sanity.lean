import Canon.AlgebraicTopology.Quasicategory.Straightening
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Canon.AlgebraicTopology.StableHomotopy.SuspensionSpectrum
import Canon.Lemmas.FoundationalLemmas.PrespectrumSuspension
import Canon.Lemmas.FoundationalLemmas.Straightening.CospanUnit
import Canon.Lemmas.FoundationalLemmas.Straightening.FiniteRealization
import Canon.Lemmas.FoundationalLemmas.Straightening.FiniteSpaces
import Canon.Lemmas.FoundationalLemmas.Straightening.PrespectrumHomotopy
import Canon.Lemmas.FoundationalLemmas.Straightening.SuspensionUnit
import Canon.Lemmas.SSet.RealizationComponents
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Tests for point-set spectra and cospans of finite spaces
-/

open CategoryTheory Opposite Simplicial SimplexCategory unitInterval

universe u

namespace StraighteningSanity

/-- `Σ^∞ ∅` is the zero spectrum: every level is a single point. -/
theorem suspensionSpectrum_empty_subsingleton (n : ℕ)
    (p q : (Prespectrum.suspensionSpectrum Empty).space n) : p = q := by
  obtain ⟨a⟩ := p
  obtain ⟨b⟩ := q
  exact Quot.sound ⟨Or.inr (by rcases a with ⟨_, e | _⟩; exact e.elim; rfl),
    Or.inr (by rcases b with ⟨_, e | _⟩; exact e.elim; rfl)⟩

/-- The non-basepoint of `(Σ^∞ pt)₀`. -/
def s0pt : (Prespectrum.suspensionSpectrum PUnit.{1}).space 0 :=
  Quot.mk _ (Fin.elim0, .inl PUnit.unit)

/-- `(Σ^∞ pt)₀ = S⁰`: exactly two points, the basepoint and `s0pt`. -/
theorem suspensionSpectrum_point_zero :
    s0pt ≠ (Prespectrum.suspensionSpectrum PUnit.{1}).base 0 ∧
      ∀ p : (Prespectrum.suspensionSpectrum PUnit.{1}).space 0,
        p = (Prespectrum.suspensionSpectrum PUnit.{1}).base 0 ∨ p = s0pt := by
  refine ⟨fun h => ?_, fun p => ?_⟩
  · have key := congrArg (Quot.lift
      (fun q : (Fin 0 → I) × (PUnit.{1} ⊕ PUnit.{1}) => Prespectrum.IsCollapsed PUnit.{1} q)
      (fun a b
        (hab : Prespectrum.IsCollapsed PUnit.{1} a ∧ Prespectrum.IsCollapsed PUnit.{1} b) =>
          propext (iff_of_true hab.1 hab.2))) h
    have hc : Prespectrum.IsCollapsed PUnit.{1}
        ((Fin.elim0, .inl PUnit.unit) : (Fin 0 → I) × (PUnit.{1} ⊕ PUnit.{1})) :=
      key.mpr (Or.inr rfl)
    rcases hc with ⟨i, _⟩ | hc
    · exact i.elim0
    · exact absurd hc (by decide)
  · obtain ⟨⟨t, ⟨⟩ | ⟨⟩⟩⟩ := p
    · exact Or.inr (congrArg (Quot.mk _) (Prod.ext (Subsingleton.elim _ _) rfl))
    · exact Or.inl (Quot.sound ⟨Or.inr rfl, Or.inr rfl⟩)

/-- The boundary of the cube is collapsed: `[0, pt]` is the basepoint of `(Σ^∞ pt)₁`. -/
theorem suspensionSpectrum_point_one_boundary :
    (Quot.mk _ ((fun _ => 0 : Fin 1 → I), .inl PUnit.unit) :
      (Prespectrum.suspensionSpectrum PUnit.{1}).space 1) =
      (Prespectrum.suspensionSpectrum PUnit.{1}).base 1 :=
  Quot.sound ⟨Or.inl ⟨0, Or.inl rfl⟩, Or.inr rfl⟩

/-- The structure map `Σ(Σ^∞ pt)₀ → (Σ^∞ pt)₁` is the identification `S¹ ∧ S⁰ = S¹`. -/
theorem suspensionSpectrum_point_structMap (s : I) :
    (Prespectrum.suspensionSpectrum PUnit.{1}).structMap 0 (s, s0pt) =
      Quot.mk _ ((fun _ => s : Fin 1 → I), .inl PUnit.unit) :=
  congrArg (Quot.mk _) (Prod.ext (funext fun i => by
    rw [Fin.fin_one_eq_zero i]; rfl) rfl)

/-- `Σ^∞` preserves identities: `Σ^∞(id_X) = 𝟙`. -/
theorem suspensionSpectrumMap_id (X : Type) [TopologicalSpace X] :
    Prespectrum.suspensionSpectrumMap (ContinuousMap.id X) =
      𝟙 (Prespectrum.suspensionSpectrum X) :=
  Prespectrum.Hom.ext (funext fun _ => ContinuousMap.ext (Quot.ind fun ⟨_, y⟩ => by
    cases y <;> rfl))

/-- `Σ^∞ f` commutes with the structure maps: `Σ^{n+1} f_+ ∘ σ_n = σ_n ∘ Σ(Σ^n f_+)`. -/
theorem suspensionSpectrumMap_structMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) (s : I) (e : (Prespectrum.suspensionSpectrum X).space n) :
    (Prespectrum.suspensionSpectrumMap f).app (n + 1)
        ((Prespectrum.suspensionSpectrum X).structMap n (s, e)) =
      (Prespectrum.suspensionSpectrum Y).structMap n
        (s, (Prespectrum.suspensionSpectrumMap f).app n e) :=
  (Prespectrum.suspensionSpectrumMap f).app_structMap n s e

/-- The identity cospan `pt → pt ← pt`. -/
def ptCospan : BordSpaces.Cospan (TopCat.of PUnit.{1}) (TopCat.of PUnit.{1}) :=
  ⟨TopCat.of PUnit.{1}, ContinuousMap.id _, ContinuousMap.id _⟩

/-- In a composite `T' ∘ T` the two boundaries are joined through the glued cylinder. -/
theorem comp_joined :
    Joined ((ptCospan.comp ptCospan).left PUnit.unit)
      ((ptCospan.comp ptCospan).right PUnit.unit) :=
  ⟨{ toFun := fun t => Quot.mk _ (.inr (.inl (PUnit.unit, t)))
     continuous_toFun := by
       exact continuous_quot_mk.comp (continuous_inr.comp (continuous_inl.comp
         (continuous_const.prodMk continuous_id)))
     source' := Quot.sound ⟨PUnit.unit, Or.inl ⟨rfl, rfl⟩⟩
     target' := Quot.sound ⟨PUnit.unit, Or.inr ⟨rfl, rfl⟩⟩ }⟩

/-- Two points glued to each other along `S⁰` give no single point but a circle: the cylinder over
the middle space stays in the composite. -/
theorem comp_not_subsingleton :
    ¬ Subsingleton ((⟨TopCat.of PUnit.{1}, ContinuousMap.id _, ContinuousMap.const _ PUnit.unit⟩ :
        BordSpaces.Cospan (TopCat.of PUnit.{1}) (TopCat.of Bool)).comp
      (⟨TopCat.of PUnit.{1}, ContinuousMap.const _ PUnit.unit, ContinuousMap.id _⟩ :
        BordSpaces.Cospan (TopCat.of Bool) (TopCat.of PUnit.{1}))).apex := by
  intro h
  let half : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have h₀ : (0 : I) ≠ half := Subtype.coe_ne_coe.1 (by norm_num [half])
  have h₁ : (1 : I) ≠ half := Subtype.coe_ne_coe.1 (by norm_num [half])
  have key := congrArg (Quot.lift (Sum.elim (fun _ => False)
      (Sum.elim (fun p => p = (true, half)) fun _ => False)) (by
        rintro _ _ ⟨v, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact eq_false fun e => h₀ (congrArg Prod.snd e)
        · exact eq_false fun e => h₁ (congrArg Prod.snd e)))
    (@Subsingleton.elim _ h (Quot.mk _ (.inr (.inl (true, half))))
      (Quot.mk _ (.inr (.inl (false, half)))))
  exact Bool.noConfusion (congrArg Prod.fst (key.mp rfl))

/-- The monoidal product is disjoint union: `pt ⊗ pt` has two points. -/
theorem tensor_not_subsingleton : ¬ Subsingleton (ptCospan.tensor ptCospan).apex := fun h =>
  Sum.inl_ne_inr
    (@Subsingleton.elim (PUnit.{1} ⊕ PUnit.{1}) h (.inl PUnit.unit) (.inr PUnit.unit))

/-- The point is a finite space: it is `|Δ[0]|`. -/
theorem point_isFiniteSpace : (TopCat.of PUnit.{u + 1}).IsFiniteSpace := by
  refine ⟨Δ[0], inferInstance, ⟨?_⟩⟩
  have : Unique (SSet.toTop.{u}.obj Δ[0]) :=
    (SimplexCategory.toTopHomeo.{u} ⦋0⦌).toEquiv.unique
  exact (Homeomorph.homeomorphOfUnique _ _).toHomotopyEquiv

/-- Degenerate case: the empty space, the unit of `⊔`, is finite: it is `|∅|`. -/
theorem empty_isFiniteSpace : (TopCat.of PEmpty.{u + 1}).IsFiniteSpace := by
  refine ⟨((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}), inferInstance, ⟨?_⟩⟩
  exact (TopCat.homeoOfIso ((Limits.IsInitial.isInitialObj SSet.toTop _
    SSet.Subcomplex.isInitialBot).uniqueUpToIso TopCat.isInitialPEmpty).symm).toHomotopyEquiv

/-- The circle `|∂Δ[2]|`, a finite space, as an object of `BordSpaces`. -/
noncomputable def circleBord : BordSpaces.{0} where
  carrier := SSet.toTop.obj (∂Δ[2] : SSet.{0})
  isFinite := ⟨(∂Δ[2] : SSet.{0}), inferInstance, ⟨ContinuousMap.HomotopyEquiv.refl _⟩⟩

/-- The cylinder `S¹ → S¹ × I ← S¹`, `z ↦ (z, 0)`, `z ↦ (z, 1)`. -/
noncomputable def cylinderCospan : BordSpaces.Cospan (TopCat.of Circle) (TopCat.of Circle) where
  apex := TopCat.of (Circle × I)
  left := ⟨fun z => (z, 0), continuous_id.prodMk continuous_const⟩
  right := ⟨fun z => (z, 1), continuous_id.prodMk continuous_const⟩

/-- The suspension spectrum `Σ^∞_+ S¹` of the circle. -/
noncomputable def circleSpectrum : Prespectrum.{0} :=
  Prespectrum.suspensionSpectrumFunctor.obj (TopCat.of Circle)

/-- An infinite discrete space is no finite space. -/
theorem not_isFiniteSpace_nat : ¬ (TopCat.of ℕ).IsFiniteSpace := by
  rintro ⟨K, hK, ⟨e⟩⟩
  have := hK
  obtain ⟨H⟩ := e.left_inv
  have hs : Function.Surjective fun v : K _⦋0⦌ => e.invFun (K.toTopVertex v) := fun n => by
    obtain ⟨v, hv⟩ := SSet.exists_joined_toTopVertex (e.toFun n)
    obtain ⟨γ⟩ := hv
    have h₁ : e.invFun (γ 0) = e.invFun (γ 1) :=
      PreconnectedSpace.constant (inferInstance : PreconnectedSpace I)
        (e.invFun.continuous.comp γ.continuous)
    have h₂ : H (0, n) = H (1, n) :=
      PreconnectedSpace.constant (inferInstance : PreconnectedSpace I)
        (H.continuous.comp (continuous_id.prodMk continuous_const))
    have h₃ : e.invFun (e.toFun n) = n := by simpa using h₂
    refine ⟨v, ?_⟩
    simp only [γ.source, γ.target] at h₁
    exact h₁.trans h₃
  exact Infinite.not_finite (α := ℕ) (Finite.of_surjective _ hs)

/-- No object of `BordSpaces` has an infinite discrete space underneath. -/
theorem bordSpaces_carrier_ne_nat : ∀ B : BordSpaces.{0}, B.carrier ≠ TopCat.of ℕ :=
  fun B h => not_isFiniteSpace_nat (h ▸ B.isFinite)

/-- The real line underlies an object of `BordSpaces`, though it is not compact. -/
theorem bordSpaces_carrier_real : ∃ B : BordSpaces.{0}, B.carrier = TopCat.of ℝ :=
  FoundationalLemmas.Straightening.exists_bordSpaces_carrier_real

/-- The carrier of an object of `BordSpaces` need be homeomorphic to no realization of a finite
simplicial set. -/
theorem bordSpaces_carrier_not_realization :
    ∃ B : BordSpaces.{0}, ∀ K : SSet.{0}, K.Finite → IsEmpty (B.carrier ≃ₜ SSet.toTop.obj K) := by
  obtain ⟨⟨T, hT⟩, rfl : T = TopCat.of ℝ⟩ := bordSpaces_carrier_real
  exact ⟨⟨_, hT⟩, fun K hK => @FoundationalLemmas.Straightening.isEmpty_real_homeomorph_toTop K hK⟩

/-- A space homotopy equivalent to a finite space is finite. -/
theorem isFiniteSpace_homotopy_invariant {B : BordSpaces.{u}} {T : TopCat.{u}}
    (e : ContinuousMap.HomotopyEquiv T B.carrier) : T.IsFiniteSpace :=
  FoundationalLemmas.Straightening.isFiniteSpace_of_homotopyEquiv e B.isFinite

/-- Level `0` of `Σ^∞_+ X` is `X` with a point added. -/
def levelZeroEquiv (X : Type) [TopologicalSpace X] :
    (Prespectrum.suspensionSpectrum X).space 0 ≃ X ⊕ PUnit.{1} where
  toFun := Quot.lift (fun q => q.2) fun a b h => by
    have key (q : (Fin 0 → I) × (X ⊕ PUnit.{1})) (hq : Prespectrum.IsCollapsed X q) :
        q.2 = .inr PUnit.unit := by
      rcases hq with ⟨i, -⟩ | hq
      · exact i.elim0
      · exact match q, hq with
          | (_, .inr _), _ => rfl
    exact (key a h.1).trans (key b h.2).symm
  invFun z := Quot.mk _ (0, z)
  left_inv := Quot.ind fun q => congrArg (Quot.mk _) (Prod.ext (Subsingleton.elim _ _) rfl)
  right_inv _ := rfl

/-- Level `0` of `Σ^∞_+ X` is `X` with an isolated base point added, as a space. -/
theorem suspensionSpectrumFunctor_level_zero_homeomorph (X : TopCat.{0}) :
    Nonempty ((Prespectrum.suspensionSpectrumFunctor.obj X).space 0 ≃ₜ X ⊕ PUnit.{1}) :=
  ⟨{ toEquiv := levelZeroEquiv X
     continuous_toFun := isQuotientMap_quot_mk.continuous_iff.2 continuous_snd
     continuous_invFun := continuous_quot_mk.comp (continuous_const.prodMk continuous_id) }⟩

/-- A point running through the interval runs through level `0` of `Σ^∞_+` of the interval
continuously: the functor keeps the topology. -/
theorem suspensionSpectrumFunctor_interval_continuous :
    Continuous fun t : I =>
      (Quot.mk _ (0, .inl t) :
        (Prespectrum.suspensionSpectrumFunctor.obj (TopCat.of I)).space 0) :=
  continuous_quot_mk.comp (continuous_const.prodMk continuous_inl)

/-- The restriction of a map of spectra to `X` in level `0` is continuous. -/
theorem suspensionSpectrum_restriction_continuous :
    ∀ (X : TopCat.{0}) (E : Prespectrum.{0})
      (g : Prespectrum.suspensionSpectrum X ⟶ E),
      Continuous fun x : X => g.app 0 (Quot.mk _ (0, .inl x)) :=
  fun X _ g => (g.app 0).continuous.comp (FoundationalLemmas.toLevelZero X).continuous

/-- The base point of a spectrum need not be closed: two points with the indiscrete topology. -/
theorem exists_base_not_closed :
    ∃ E : Prespectrum.{0}, ¬ IsClosed ({E.base 0} : Set (E.space 0)) := by
  let E : Prespectrum.{0} :=
    { space := fun _ => (TopCat.trivial.{0}.obj Bool : TopCat.{0})
      base := fun _ => false
      structMap := fun _ => ContinuousMap.const _ false
      structMap_zero := fun _ _ => rfl
      structMap_one := fun _ _ => rfl
      structMap_base := fun _ _ => rfl }
  refine ⟨E, fun h => ?_⟩
  have ho : @IsOpen Bool ⊤ {false}ᶜ := h.isOpen_compl
  rcases (TopologicalSpace.isOpen_top_iff _).1 ho with e | e
  · exact (Set.eq_empty_iff_forall_notMem.1 e true) fun c => Bool.noConfusion c
  · exact (Set.eq_univ_iff_forall.1 e false) rfl

/-- Maps out of `Σ^∞_+ X` are exactly the continuous maps out of `X` into level `0`: each such
map extends, in one way, to a map of spectra. -/
theorem suspensionSpectrumFunctor_existsUnique (X : TopCat.{0}) (E : Prespectrum.{0})
    (f : C(X, E.space 0)) :
    ∃! g : Prespectrum.suspensionSpectrumFunctor.obj X ⟶ E,
      ∀ x : X, g.app 0 (Quot.mk _ (0, .inl x)) = f x :=
  ⟨FoundationalLemmas.transposeHom f, fun _ => rfl, fun _ hg =>
    FoundationalLemmas.hom_suspensionSpectrum_ext (ContinuousMap.ext hg)⟩

/-- Every point of level `0` of a spectrum is the image of the non-base point of the sphere
spectrum under one map of spectra: `Hom(Σ^∞_+ pt, E) = E_0`. -/
theorem point_hom_existsUnique (E : Prespectrum.{0}) (x : E.space 0) :
    ∃! g : Prespectrum.suspensionSpectrum PUnit.{1} ⟶ E,
      g.app 0 (Quot.mk _ (0, .inl PUnit.unit)) = x :=
  ⟨FoundationalLemmas.transposeHom (ContinuousMap.const _ x), rfl, fun _ hg =>
    FoundationalLemmas.hom_suspensionSpectrum_ext (ContinuousMap.ext fun _ => hg)⟩

/-- Two steps out of level `0` of the sphere spectrum: the suspension coordinate of the later step
is the first coordinate of the square, as in `S¹ ∧ (S¹ ∧ S⁰)`. -/
theorem suspensionSpectrum_point_structMap_twice :
    ∀ s t : I, (Prespectrum.suspensionSpectrum PUnit.{1}).structMap 1
        (s, (Prespectrum.suspensionSpectrum PUnit.{1}).structMap 0
          (t, Quot.mk _ (0, .inl PUnit.unit))) =
      Quot.mk _ ((Fin.cons s fun _ => t : Fin 2 → I), .inl PUnit.unit) := by
  intro s t
  refine congrArg (Quot.mk _) (Prod.ext (funext fun i => ?_) rfl)
  fin_cases i <;> rfl

/-- `Σ^∞_+` preserves all small colimits, being a left adjoint. -/
theorem suspensionSpectrumFunctor_preservesColimits :
    Limits.PreservesColimitsOfSize.{u, u} Prespectrum.suspensionSpectrumFunctor.{u} :=
  FoundationalLemmas.suspensionSpectrumFunctor_preservesColimits

/-- There is exactly one map from the spectrum of the empty space to any spectrum. -/
theorem suspensionSpectrum_empty_hom_existsUnique (E : Prespectrum.{0}) :
    ∃! _g : Prespectrum.suspensionSpectrum Empty ⟶ E, True :=
  ⟨FoundationalLemmas.transposeHom ⟨fun e => e.elim, continuous_of_discreteTopology⟩, trivial,
    fun _ _ => FoundationalLemmas.hom_suspensionSpectrum_ext (ContinuousMap.ext fun e => e.elim)⟩

/-- The functor takes the empty space to a spectrum with one point in each level. -/
theorem suspensionSpectrumFunctor_empty_subsingleton :
    ∀ n, Subsingleton ((Prespectrum.suspensionSpectrumFunctor.obj (TopCat.of Empty)).space n) :=
  fun n => ⟨suspensionSpectrum_empty_subsingleton n⟩

/-- An interior point of the cube times `X` is not collapsed: the structure map of the sphere
spectrum takes `1/2` and the non-base point away from the base point. -/
theorem suspensionSpectrum_point_structMap_ne_base :
    (Prespectrum.suspensionSpectrum PUnit.{1}).structMap 0
        (⟨1 / 2, by norm_num, by norm_num⟩, Quot.mk _ (0, .inl PUnit.unit)) ≠
      (Prespectrum.suspensionSpectrum PUnit.{1}).base 1 := by
  intro h
  have key := congrArg (Quot.lift
    (fun q : (Fin 1 → I) × (PUnit.{1} ⊕ PUnit.{1}) => Prespectrum.IsCollapsed PUnit.{1} q)
    (fun a b (hab : Prespectrum.IsCollapsed PUnit.{1} a ∧ Prespectrum.IsCollapsed PUnit.{1} b) =>
      propext (iff_of_true hab.1 hab.2))) h
  rcases key.mpr (Or.inr rfl) with ⟨i, hi⟩ | hi
  · fin_cases i
    rcases hi with hi | hi <;> exact absurd (congrArg Subtype.val hi) (by norm_num)
  · exact Bool.noConfusion hi

/-- `Σ^∞_+` of the one-point space has two points in level `0`, `Σ^∞_+` of two points three. -/
theorem suspensionSpectrum_level_zero_card :
    Nat.card ((Prespectrum.suspensionSpectrum PUnit.{1}).space 0) = 2 ∧
      Nat.card ((Prespectrum.suspensionSpectrum Bool).space 0) = 3 :=
  ⟨by rw [Nat.card_congr (levelZeroEquiv PUnit.{1}), Nat.card_sum]; simp,
    by rw [Nat.card_congr (levelZeroEquiv Bool), Nat.card_sum]; simp⟩

/-- In a spectrum with totally disconnected levels all structure maps are constant at the base
point. -/
theorem structMap_eq_base_of_totallyDisconnected (E : Prespectrum.{0})
    (h : ∀ n, TotallyDisconnectedSpace (E.space n)) (n : ℕ) (s : I) (e : E.space n) :
    E.structMap n (s, e) = E.base (n + 1) := by
  have := h (n + 1)
  exact ((isPreconnected_range ((E.structMap n).continuous.comp
    (continuous_id.prodMk (continuous_const (y := e))))).subsingleton ⟨s, rfl⟩ ⟨0, rfl⟩).trans
      (E.structMap_zero n e)

/-- A levelwise based map that is the identity in level `0` and constant above is no map of the
sphere spectrum to itself. -/
theorem not_hom_identity_then_constant :
    ¬ ∃ g : Prespectrum.suspensionSpectrum PUnit.{1} ⟶ Prespectrum.suspensionSpectrum PUnit.{1},
      g.app 0 (Quot.mk _ (0, .inl PUnit.unit)) = Quot.mk _ (0, .inl PUnit.unit) ∧
        ∀ x, g.app 1 x = (Prespectrum.suspensionSpectrum PUnit.{1}).base 1 := by
  rintro ⟨g, h0, h1⟩
  apply suspensionSpectrum_point_structMap_ne_base
  have h := g.app_structMap 0 ⟨1 / 2, by norm_num, by norm_num⟩ (Quot.mk _ (0, .inl PUnit.unit))
  rw [h1, h0] at h
  exact h.symm

/-- `Σ^∞_+` of a point is the sphere spectrum. -/
theorem suspensionSpectrum_point_iso_sphereSpectrum :
    Nonempty ((FoundationalLemmas.prespectrumEquivSequentialSpectrum.functor.obj
      (Prespectrum.suspensionSpectrum PUnit.{u + 1})) ≅ SequentialSpectrum.sphereSpectrum.{u}) :=
  ⟨FoundationalLemmas.Straightening.suspensionSpectrumPointIso⟩

/-- Inverting the maps that are isomorphisms on all `π_n` turns the category of prespectra into
the stable homotopy category: the homotopy category of the model. -/
theorem prespectrum_localisation_is_stableHomotopyCategory :
    (FoundationalLemmas.toSequentialSpectrum.{u} ⋙
        SequentialSpectrum.toHomotopyCategory).IsLocalization
      FoundationalLemmas.Straightening.stableEquivalences.{u} :=
  FoundationalLemmas.Straightening.isLocalization_toHomotopyCategory

/-- A homotopy equivalence of spaces becomes invertible after `Σ^∞_+` in the stable homotopy
category. -/
theorem suspensionSpectrumFunctor_isIso_of_homotopyEquiv {X Y : TopCat.{u}}
    (e : ContinuousMap.HomotopyEquiv X Y) :
    IsIso ((Prespectrum.suspensionSpectrumFunctor ⋙ FoundationalLemmas.toSequentialSpectrum ⋙
      SequentialSpectrum.toHomotopyCategory).map (TopCat.ofHom e.toFun)) :=
  FoundationalLemmas.Straightening.isIso_toHomotopyCategory_suspensionSpectrumFunctor_map e

/-- In the stable homotopy category `Σ^∞_+` of a point corepresents `π_0`. -/
theorem suspensionSpectrum_point_corepresents_pi_zero (E : SequentialSpectrum.{u}) :
    Nonempty (SequentialSpectrum.HomotopyClasses
      (FoundationalLemmas.toSequentialSpectrum.obj (Prespectrum.suspensionSpectrum PUnit.{u + 1}))
        E ≃ E.homotopyGroup 0) :=
  ⟨FoundationalLemmas.Straightening.suspensionPointClassesEquiv E⟩

/-- In the stable homotopy category `Σ^∞_+` of a point is not the zero spectrum. -/
theorem suspensionSpectrum_point_not_zero :
    IsEmpty (SequentialSpectrum.toHomotopyCategory.obj
        (FoundationalLemmas.toSequentialSpectrum.obj
          (Prespectrum.suspensionSpectrum PUnit.{u + 1})) ≅
      SequentialSpectrum.toHomotopyCategory.obj SequentialSpectrum.pointSpectrum.{u}) :=
  FoundationalLemmas.Straightening.isEmpty_iso_suspensionPoint_pointSpectrum

/-- The identification with the suspension spectrum of `X_+` is natural in the space. -/
theorem suspensionSpectrumMap_natural {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) :
    FoundationalLemmas.toSequentialSpectrum.map (Prespectrum.suspensionSpectrumMap f) ≫
        (FoundationalLemmas.Straightening.suspensionSpectrumIso Y).hom =
      (FoundationalLemmas.Straightening.suspensionSpectrumIso X).hom ≫
        SequentialSpectrum.suspensionSpectrumMap (FoundationalLemmas.Straightening.plusMap f) rfl :=
  FoundationalLemmas.Straightening.suspensionSpectrumIso_hom_naturality f

/-- On homotopy categories: `K ↦ Σ^∞_+ |K|` descends to the simplicial sets with the weak
equivalences inverted, and there sends the point to an object corepresenting `π_0`. -/
theorem suspensionSpectrumFunctor_descends_to_homotopy_categories :
    ∃ F : FoundationalLemmas.Straightening.spaceWeakEquivalences.{u}.Localization ⥤
        SequentialSpectrum.HomotopyCategory.{u},
      FoundationalLemmas.Straightening.spaceWeakEquivalences.Q ⋙ F =
          SSet.toTop ⋙ Prespectrum.suspensionSpectrumFunctor ⋙
            FoundationalLemmas.toSequentialSpectrum ⋙ SequentialSpectrum.toHomotopyCategory ∧
        ∀ E : SequentialSpectrum.{u}, Nonempty
          ((F.obj (FoundationalLemmas.Straightening.spaceWeakEquivalences.Q.obj Δ[0]) ⟶
            SequentialSpectrum.toHomotopyCategory.obj E) ≃ E.homotopyGroup 0) :=
  ⟨_, FoundationalLemmas.Straightening.spacesSuspensionFunctor_fac, fun E =>
    ⟨FoundationalLemmas.Straightening.spacesSuspensionPointClassesEquiv E⟩⟩

/-- Composing a cospan with the identity gives a cospan homotopy equivalent to it, compatibly
with both legs. -/
theorem cospan_id_comp {U V : TopCat.{u}} (T : BordSpaces.Cospan U V) :
    ∃ e : ContinuousMap.HomotopyEquiv ((BordSpaces.Cospan.id U).comp T).apex T.apex,
      e.toFun.comp ((BordSpaces.Cospan.id U).comp T).left = T.left ∧
        e.toFun.comp ((BordSpaces.Cospan.id U).comp T).right = T.right :=
  FoundationalLemmas.Straightening.exists_homotopyEquiv_id_comp T

/-- The identity cospan is also a right unit up to homotopy equivalence, compatibly with both
legs. -/
theorem cospan_comp_id {U V : TopCat.{u}} (T : BordSpaces.Cospan U V) :
    ∃ e : ContinuousMap.HomotopyEquiv (T.comp (BordSpaces.Cospan.id V)).apex T.apex,
      e.toFun.comp (T.comp (BordSpaces.Cospan.id V)).left = T.left ∧
        e.toFun.comp (T.comp (BordSpaces.Cospan.id V)).right = T.right :=
  FoundationalLemmas.Straightening.exists_homotopyEquiv_comp_id T

/-- The prespectra are the sequential spectra of stable homotopy theory, and `Σ^∞_+ X` is the
suspension spectrum of `X` with a base point added. -/
theorem suspensionSpectrum_iso_sequentialSpectrum (X : Type u) [TopologicalSpace X] :
    Nonempty ((FoundationalLemmas.prespectrumEquivSequentialSpectrum.functor.obj
      (Prespectrum.suspensionSpectrum X)) ≅
        SequentialSpectrum.suspensionSpectrum (X ⊕ PUnit.{u + 1}) (.inr PUnit.unit)) :=
  ⟨FoundationalLemmas.Straightening.suspensionSpectrumIso X⟩

end StraighteningSanity
