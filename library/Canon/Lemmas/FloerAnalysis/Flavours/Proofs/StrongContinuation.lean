/-
Continuation in all flavours on a set of generators with a strong domain antichain.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.Equivalence
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.RegularContinuation
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.ParityZero

/-!
# The homology of all flavours does not depend on the path or on the data

On a set of generators with a strong domain antichain, as on a strongly admissible diagram for a
Spin^c structure, the discs of index one and the solutions of index zero of a generic family of
paths between two generators are finitely many in all (Ozsváth and Szabó, Lemma 4.14).  So their
counts have finite support and act on the levels of each flavour.  The constants make the map of
the family triangular for the order by non-negative domains of index zero, so it is bijective on
the chains of each flavour, and it gives an isomorphism of the homologies linear over the
polynomials (ibid., Theorem 4.1 and p.52).

## Main results

* `FloerAnalysis.AnalyticData.hasFiniteSupport_setCount`: the counts have finite support.
* `FloerAnalysis.AnalyticData.nonempty_levelHomology_equiv`: two paths of one choice of data.
* `FloerAnalysis.FlavourLevels.nonempty_levelHomology_equiv_of_strong`: any two data.
-/

open scoped Manifold ContDiff ENNReal Polynomial
open Set HeegaardFloer FloerAnalysis.Degeneration

noncomputable section

namespace FloerAnalysis

namespace DiscLevels

/-- Finitely many classes have finitely many multiplicities at a point off the circles. -/
theorem finite_setOf_exists_isClassMultiplicity {S : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ} {α β : Fin d → Circle → S} {z : S}
    {x y : Gen α β} {T : Type*} [Finite T] (φ : T → Cls α β x y)
    (hz : z ∈ offCurves (range ∘ α) (range ∘ β)) :
    {n : ℤ | ∃ t, IsClassMultiplicity (range ∘ α) (range ∘ β) z (φ t) n}.Finite := by
  refine (finite_iUnion fun t : T => show {n : ℤ | IsClassMultiplicity (range ∘ α) (range ∘ β) z
    (φ t) n}.Finite from Set.Subsingleton.finite fun n hn n' hn' =>
      (existsUnique_mult (φ t) hz).unique hn hn').subset fun n ⟨t, ht⟩ => mem_iUnion.2 ⟨t, ht⟩

end DiscLevels

namespace FlavourLevels

/-- On the levels of a flavour `U` commutes with the differential. -/
private theorem commute_lowerLevel {R : Type*} [CommRing R] {G : Type*} [Finite G]
    {c : G → G → ℤ → R} (f : Flavour) (hs : IsSummable c f.levels)
    (hc : ∀ x y n, n < 0 → c x y n = 0) :
    Commute (lowerLevel R G f.levels) (levelDifferential c f.levels) := by
  refine LinearMap.ext fun v => ?_
  change lowerLevel R G f.levels (levelMap c f.levels v) =
    levelMap c f.levels (lowerLevel R G f.levels v)
  exact lowerLevel_levelMap f hs hc v

/-- In a strong antichain a non-negative domain of index zero from a generator to itself is
zero, being comparable with its double. -/
theorem HasStrongDomainAntichain.eq_zero {D : PointedDiagram} {S : Set D.Generator}
    (h : HasStrongDomainAntichain D S) (x : D.Generator) (hx : x ∈ S)
    (φ : Cls D.lower D.upper x x) (f : D.Surface → ℤ)
    (hφ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 0)
    (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    (_ : ∀ i, f (D.w i) ∈ (⊤ : AddSubmonoid ℤ))
    (hf0 : ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f q) :
    ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f q = 0 := fun q hq =>
  add_eq_right.1 (h x hx x hx φ (juxtapose φ φ) f (f + f) 0 hφ
    ((isMaslovIndex_juxtapose D.isCurveFamily_lower D.isCurveFamily_upper D.crosses x.2 x.2 x.2
      hφ hφ _).2 (add_zero 0).symm) hf (isDomain_juxtapose x.2 x.2 x.2 hf hf)
    (fun p hp => le_add_of_nonneg_left (hf0 p hp)) q hq).symm

end FlavourLevels

namespace AnalyticData

open Continuation (IsPathJoining IsRegularMember)

variable {D : PointedDiagram} (A : AnalyticData D) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hp : 2 < p) (hp' : p ≠ ⊤) (hk : D.k = 1) (m : Fin D.k)
  {S : Set D.Generator} (hanti : FlavourLevels.HasStrongDomainAntichain D S)

section Path

variable {J : D.target.Path D.d} (hJ : A.IsPath J) (hreg : D.IsMinusRegular p J)

include A hp hp' hk hanti hJ hreg in
/-- The discs of index one between two generators of the set are finitely many. -/
theorem finite_disc_of_strong {x y : Gen D.lower D.upper} (hx : x ∈ S) (hy : y ∈ S) :
    Finite (Disc D.lower D.upper J x y) := by
  obtain ⟨l, w, hw⟩ := A.exists_range_eq_marked
  have hsq := A.squareInputs hp hp' hJ hreg hk hw
  have : Finite {t : Disc D.lower D.upper J x y // True} :=
    DiscLevels.finite_of_exponent_antichain (T := Disc D.lower D.upper J x y)
      (fun t => exponent D.lower D.upper w t.1.1) (hsq.finite x y) (fun _ => True)
      fun t t' _ _ => A.exponent_eq_of_le_of_strong hw hanti hx hy t.1.2 t'.1.2
        (fun i => hsq.nonneg _ _ _ ⟨_, t.2.2⟩ i) (fun i => hsq.nonneg _ _ _ ⟨_, t'.2.2⟩ i)
  exact Finite.of_equiv _ (Equiv.subtypeUnivEquiv fun _ => trivial)

include A hp hp' hk hanti hJ hreg in
/-- **The counts have finite support** on a set with a strong domain antichain. -/
theorem hasFiniteSupport_setCount :
    FlavourLevels.HasFiniteSupport (FlavourLevels.setCount D m J S) where
  neg := FlavourLevels.setCount_of_neg m J S
  finite x y := by
    have hfin := A.finite_disc_of_strong hp hp' hk hanti hJ hreg x.2 y.2
    refine (DiscLevels.finite_setOf_exists_isClassMultiplicity
      (fun t : Disc D.lower D.upper J x.1 y.1 => t.1.1) (D.w_notMem m)).subset fun n hn => ?_
    replace hn : DiscLevels.count D.lower D.upper (D.w m) J x.1 y.1 n ≠ 0 := hn
    have hn0 : 0 ≤ n := not_lt.1 fun h => hn (DiscLevels.count_of_neg _ _ h)
    rw [DiscLevels.levelCount_eq_natCard D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
      (D.w_notMem m) hn0 inferInstance] at hn
    obtain ⟨⟨t, ht⟩⟩ := (Nat.card_ne_zero.1 fun h => hn (by rw [h, Nat.cast_zero])).1
    exact ⟨t, ht⟩

end Path

variable {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hJ₀ : A.IsPath J₀) (hr₀ : D.IsMinusRegular p J₀)
  (hJ₁ : A.IsPath J₁) (hr₁ : D.IsMinusRegular p J₁)

section Family

variable {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hjoin : IsPathJoining K J₀ J₁ 1) (hK : ∀ t, A.IsPath (K t))
  (hreg : ∀ (a b : D.Generator) (φ : Cls D.lower D.upper a b),
    ∀ u ∈ familyPoints K a b φ, (∃ z z', u z ≠ u z') →
      IsRegularMember p K (TR.lowerTorus D) (TR.upperTorus D) a.1 b.1 u)

include hp hp' hk hJ₀ hr₀ hJ₁ hr₁ hjoin hK hreg hanti in
/-- The solutions of index zero between two generators of the set are finitely many. -/
theorem finite_point_of_strong {x y : Gen D.lower D.upper} (hx : x ∈ S) (hy : y ∈ S) :
    Finite (Point (familyPoints K) x y) := by
  obtain ⟨l, w, hw⟩ := A.exists_range_eq_marked
  have hoff := A.mem_offCurves_of_range_eq hw
  have : Finite {t : Point (familyPoints K) x y // True} :=
    DiscLevels.finite_of_exponent_antichain (T := Point (familyPoints K) x y)
      (fun t => exponent D.lower D.upper w t.1.1)
      (finite_familyPoints hk A hp hp' hJ₀ hr₀ hJ₁ hr₁ hjoin hK hreg hw x y) (fun _ => True)
      fun t t' _ _ => A.exponent_eq_of_le_of_strong hw hanti hx hy t.1.2 t'.1.2
        (fun i r hr => nonneg_familyPoints A hK ⟨_, t.2.2⟩ (hoff i) hr)
        (fun i r hr => nonneg_familyPoints A hK ⟨_, t'.2.2⟩ (hoff i) hr)
  exact Finite.of_equiv _ (Equiv.subtypeUnivEquiv fun _ => trivial)

include hp hp' hk hJ₀ hr₀ hJ₁ hr₁ hjoin hK hreg hanti in
/-- **The numbers of solutions have finite support** on a set with a strong domain antichain. -/
theorem hasFiniteSupport_pointCount :
    FlavourLevels.HasFiniteSupport
      (fun a b : S => DiscLevels.pointCount (familyPoints K) (D.w m) a.1 b.1) where
  neg _ _ _ hn := (A.mapInputs hp hp' hk m hJ₀ hr₀ hJ₁ hr₁ hjoin hK hreg
    hanti.hasDomainAntichain).pointCount_of_neg _ _ hn
  finite x y := by
    have := A.finite_point_of_strong hp hp' hk hanti hJ₀ hr₀ hJ₁ hr₁ hjoin hK hreg x.2 y.2
    refine (DiscLevels.finite_setOf_exists_isClassMultiplicity
      (fun t : Point (familyPoints K) x.1 y.1 => t.1.1) (D.w_notMem m)).subset fun n hn => ?_
    obtain ⟨⟨t, ht⟩⟩ := (Nat.card_ne_zero.1 fun h => hn (by
      rw [DiscLevels.pointCount, h, Nat.cast_zero])).1
    exact ⟨t, ht⟩

end Family

include hp hp' hk hJ₀ hr₀ hJ₁ hr₁ hanti in
/-- **Two regular paths of one choice of data have isomorphic homology in every flavour** on a
set closed under classes with a strong domain antichain and vanishing parities. -/
theorem nonempty_levelHomology_equiv (hS : FlavourLevels.IsClassClosed D S)
    (hpar₀ : ∀ x ∈ S, parity D.lower D.upper J₀ x = 0)
    (hpar₁ : ∀ x ∈ S, parity D.lower D.upper J₁ x = 0) (f : Flavour) :
    Nonempty (levelHomology (FlavourLevels.setCount D m J₀ S) f.levels ≃ₗ[(ZMod 2)[X]]
      levelHomology (FlavourLevels.setCount D m J₁ S) f.levels) := by
  obtain ⟨K, hjoin, hK, hreg⟩ := Continuation.exists_genericFamily A hp hp' hJ₀ hJ₁
  obtain ⟨l, w, hw⟩ := A.exists_range_eq_marked
  have hclosed : ∀ x y : Gen D.lower D.upper, x ∈ S → Nonempty (Cls D.lower D.upper x y) → y ∈ S :=
    fun x y hx hc => (hS x y hc).1 hx
  have h₀ := A.levelInputs hp hp' hJ₀ hr₀ hk m hw hanti.hasDomainAntichain hclosed hpar₀
  have h₁ := A.levelInputs hp hp' hJ₁ hr₁ hk m hw hanti.hasDomainAntichain hclosed hpar₁
  have hN := A.mapInputs hp hp' hk m hJ₀ hr₀ hJ₁ hr₁ hjoin hK hreg hanti.hasDomainAntichain
  have hs₀ := A.hasFiniteSupport_setCount hp hp' hk m hanti hJ₀ hr₀
  have hs₁ := A.hasFiniteSupport_setCount hp hp' hk m hanti hJ₁ hr₁
  have hsF := A.hasFiniteSupport_pointCount hp hp' hk m hanti hJ₀ hr₀ hJ₁ hr₁ hjoin hK hreg
  obtain ⟨wt, hwt⟩ := A.exists_weight_lt hk m hjoin hK (S := S) ⊤ hanti.eq_zero
  have := D.finite_generator
  have : Finite S := Subtype.finite
  set F : S → S → ℤ → ZMod 2 :=
    fun a b => DiscLevels.pointCount (familyPoints K) (D.w m) a.1 b.1
  have htri : FlavourLevels.IsTriangular (Equiv.refl S) wt F :=
    ⟨fun x => by
      rw [Equiv.refl_apply, show F x x 0 = 1 from
        A.pointCount_self_zero hp hp' hk m hJ₀ hr₀ hjoin hK hanti.hasDomainAntichain x.2]
      exact isUnit_one,
    fun x y n hne => hwt x y n (AddSubmonoid.mem_top n) hne⟩
  have hsq : ∀ {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)},
      DiscLevels.Inputs D.lower D.upper (D.w m) J S →
      FlavourLevels.HasFiniteSupport (FlavourLevels.setCount D m J S) → ∀ v,
      levelMap (FlavourLevels.setCount D m J S) f.levels
        (levelMap (FlavourLevels.setCount D m J S) f.levels v) = 0 := fun {J} h hs v => by
    rw [FlavourLevels.levelMap_levelMap hs hs f,
      show FlavourLevels.convolve (FlavourLevels.setCount D m J S)
        (FlavourLevels.setCount D m J S) = 0 from funext fun x => funext fun y => funext fun n =>
          h.convolve_eq_zero D.isCurveFamily_lower D.isCurveFamily_upper D.crosses x y n]
    simp [levelMap, Finsupp.linearCombination_apply]
  have hA : ∀ v, levelMap F f.levels (levelMap (FlavourLevels.setCount D m J₀ S) f.levels v) =
      levelMap (FlavourLevels.setCount D m J₁ S) f.levels (levelMap F f.levels v) := fun v => by
    rw [FlavourLevels.levelMap_levelMap hs₀ hsF f, FlavourLevels.levelMap_levelMap hsF hs₁ f]
    refine congrArg (levelMap · f.levels v) (funext fun x => funext fun y => funext fun n => ?_)
    exact hN.convolve_comm D.isCurveFamily_lower D.isCurveFamily_upper D.crosses (D.w_notMem m)
      hclosed h₀.finite h₁.finite h₀.nonneg h₁.nonneg x y n
  set e := LinearEquiv.ofBijective (levelMap F f.levels)
    (FlavourLevels.bijective_levelMap_of_isTriangular htri (hsF.isSummable _))
  refine PolynomialHomology.exists_linearEquiv_of_bijective
    (FlavourLevels.commute_lowerLevel f (hs₀.isSummable _) hs₀.neg)
    (FlavourLevels.commute_lowerLevel f (hs₁.isSummable _) hs₁.neg)
    (levelMap F f.levels) e.symm.toLinearMap 0 0 LinearMap.id LinearMap.id
    (hsq h₀ hs₀) (hsq h₁ hs₁) hA (fun v => e.injective ?_)
    (fun v => (FlavourLevels.lowerLevel_levelMap f (hsF.isSummable _) hsF.neg v).symm)
    Function.bijective_id Function.bijective_id (fun v => ?_) fun v => ?_
  · refine (e.apply_symm_apply _).trans ?_
    refine Eq.trans ?_ (hA (e.symm v)).symm
    exact congrArg (levelMap _ f.levels) (e.apply_symm_apply v).symm
  · simp [e]
  · simp [e]

end AnalyticData

namespace FlavourLevels

/-- **The homology of every flavour of a set with a strong domain antichain does not depend on
the path or on the data**, given the inputs for the vanishing of the parities. -/
theorem nonempty_levelHomology_equiv_of_strong {D : PointedDiagram} (hk : D.k = 1)
    (I : MinusParity.SystemInputs) {S : Set D.Generator} (hS : IsClassClosed D S)
    (hanti : HasStrongDomainAntichain D S) (A A' : AnalyticData D) {J J' : PlusPath D}
    (hJ : IsPlusRegular A J) (hJ' : IsPlusRegular A' J') (m m' : Fin D.k) (f : Flavour) :
    Nonempty (levelHomology (setCount D m J S) f.levels ≃ₗ[(ZMod 2)[X]]
      levelHomology (setCount D m' J' S) f.levels) := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  rw [Subsingleton.elim m' m]
  refine A.rel_of_two_data A'
    (fun K => D.IsMinusRegular 3 K)
    (R := fun K K' => Nonempty (levelHomology (setCount D m K S) f.levels ≃ₗ[(ZMod 2)[X]]
      levelHomology (setCount D m K' S) f.levels))
    (fun _ _ _ ⟨e⟩ ⟨e'⟩ => ⟨e.trans e'⟩)
    (fun K K' h h' hr hr' => A.nonempty_levelHomology_equiv hp ENNReal.ofNat_ne_top hk m hanti
      h hr h' hr' hS (fun x _ => MinusParity.parity_eq_zero I D hk A h hr x)
      (fun x _ => MinusParity.parity_eq_zero I D hk A h' hr' x) f)
    (fun K K' h h' hr hr' => A'.nonempty_levelHomology_equiv hp ENNReal.ofNat_ne_top hk m hanti
      h hr h' hr' hS (fun x _ => MinusParity.parity_eq_zero I D hk A' h hr x)
      (fun x _ => MinusParity.parity_eq_zero I D hk A' h' hr' x) f)
    (fun B _ => ?_) hJ.1 hJ.2 hJ'.1 hJ'.2
  obtain ⟨G, hG, hGd, hGP⟩ := AnalyticData.holdsForGenericPath_isMinusRegular
    B hp ENNReal.ofNat_ne_top
  exact ⟨G, hG, hGd, fun K hK => (hGP K hK).2⟩

end FlavourLevels

end FloerAnalysis
