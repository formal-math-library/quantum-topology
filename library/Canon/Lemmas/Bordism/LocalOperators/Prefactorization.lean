/-
The local operators of a topological field theory as a locally constant prefactorization algebra.
-/
import Canon.FieldTheory.TranslationAction
import Canon.Lemmas.Bordism.LocalOperators.RoundBalls
import Canon.Lemmas.Bordism.Proofs.OperatorAlgebras
import Canon.Lemmas.FurtherNotions.CompletedDescent.Examples

/-!
# Local operators of a topological field theory

A topological field theory is a functor on bordisms.  Its value on the sphere is the value of an
algebra of discs, with the ball without smaller balls as structure maps, and this algebra is locally
constant.

## Main definitions

* `BordismB.IsRoundDomain W ι c r B a`: the bordism `W` is a round ball without the set `B`.

## Main results

* `BordismB.TQFT.map_eq_id_of_isRoundDomain`: they do not depend on the ball, in any target.
* `BordismB.TQFT.exists_isLocallyConstantOnBalls`: the local operators are a locally constant
  prefactorization algebra.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal TopologicalSpace
open BordismB.HandleCalculus.RoundAlgebra FurtherNotions.PrefactorizationAlgebra
open scoped Manifold ContDiff TensorProduct

noncomputable section

universe u

namespace BordismB

local notation "𝕊" => ClosedOrientedManifold.sphere

variable {m : ℕ}

/-- The map `ι` identifies the bordism `W` from `M` to the sphere `S^m` with the closed ball of
radius `r` about `c` without the set `B`: it realises `W` as this domain of `ℝ^(m + 1)`, with its
orientation, the incoming end is carried to its place by `a`, and the outgoing sphere to the
boundary of the ball by `z ↦ c + r z`. -/
def IsRoundDomain {M : ClosedOrientedManifold m} (W : BordismB M (𝕊 m))
    (ι : W.carrier → EuclideanSpace ℝ (Fin (m + 1))) (c : EuclideanSpace ℝ (Fin (m + 1))) (r : ℝ)
    (B : Set (EuclideanSpace ℝ (Fin (m + 1)))) (a : M.carrier → EuclideanSpace ℝ (Fin (m + 1))) :
    Prop :=
  W.IsEuclideanDomain ι ∧ Set.range ι = Metric.closedBall c r \ B ∧
    (∀ x, ι (W.inCollar (Manifold.halfLineMk 0, x)) = a x) ∧
    ∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      ι (W.outCollar (Manifold.halfLineMk 0, z)) = c + r • (z : EuclideanSpace ℝ (Fin (m + 1)))

/-- The parametrisation `z ↦ c + r z` of a round sphere. -/
def roundSphere (c : EuclideanSpace ℝ (Fin (m + 1))) (r : ℝ)
    (z : (𝕊 m).carrier) : EuclideanSpace ℝ (Fin (m + 1)) :=
  c + r • z.1

/-- Round domains are those realised in Euclidean space as a round model. -/
theorem exists_isRoundDomain_iff (hm : 0 < m) {M : ClosedOrientedManifold m}
    {W : BordismB M (𝕊 m)} {c : EuclideanSpace ℝ (Fin (m + 1))} {r : ℝ}
    {B : Set (EuclideanSpace ℝ (Fin (m + 1)))} {a : M.carrier → EuclideanSpace ℝ (Fin (m + 1))} :
    (∃ ι, W.IsRoundDomain ι c r B a) ↔ (ballModel hm).Realises W (Metric.closedBall c r \ B) a
      ((ballModel hm).boundary (hom c r)) :=
  exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun z =>
      (congrArg (fun v => _ = v) (ballModel_boundary hm (hom c r) z).symm).to_iff

/-- A commutative algebra on every open, in degree zero. -/
def constantData (X : Type*) [TopologicalSpace X] (k A : Type u) [CommRing k] [CommRing A]
    [Algebra k A] : ElementData k X where
  E := A
  S _ p := if p = 0 then ⊤ else ⊥
  δ := 0
  m := LinearMap.mul k A
  one := 1
  mono _ _ := le_rfl
  δ_mem _ _ _ := zero_mem _
  δ_δ _ := rfl
  m_mem := by
    intro U V W _ _ _ p q r hr x y hx hy
    by_cases hp : p = 0
    · by_cases hq : q = 0
      · rw [if_pos (by omega)]
        trivial
      · rw [if_neg hq] at hy
        rw [(Submodule.mem_bot k).1 hy, map_zero]
        exact zero_mem _
    · rw [if_neg hp] at hx
      rw [(Submodule.mem_bot k).1 hx, map_zero]
      exact zero_mem _
  one_mem := by simp
  leibniz := by
    intros
    simp
  comm := by
    intro U V _ p q x y hx hy
    by_cases hp : p = 0
    · simp [hp, mul_comm]
    · rw [if_neg hp] at hx
      simp [(Submodule.mem_bot k).1 hx]
  assoc := by
    intros
    exact mul_assoc _ _ _
  one_m _ := one_mul _

/-- In degree zero it is the algebra. -/
theorem constantData_zero {X : Type*} [TopologicalSpace X] {k A : Type u} [CommRing k] [CommRing A]
    [Algebra k A] (U : Opens X) : (constantData X k A).S U 0 = ⊤ :=
  (if_pos rfl : (if (0 : ℤ) = 0 then (⊤ : Submodule k A) else ⊥) = ⊤)

/-- In the other degrees it is zero. -/
theorem constantData_of_ne {X : Type*} [TopologicalSpace X] {k A : Type u} [CommRing k] [CommRing A]
    [Algebra k A] (U : Opens X) {p : ℤ} (hp : p ≠ 0) : (constantData X k A).S U p = ⊥ :=
  (if_neg hp : (if p = 0 then (⊤ : Submodule k A) else ⊥) = ⊥)

/-- The open ball, as an open subset. -/
abbrev openBall (c : EuclideanSpace ℝ (Fin (m + 1))) (r : ℝ) :
    Opens (EuclideanSpace ℝ (Fin (m + 1))) :=
  ⟨Metric.ball c r, Metric.isOpen_ball⟩

/-- **Local operators do not depend on the ball**, for a topological field theory with values in any
symmetric monoidal category: a ball without a smaller one is taken to the identity of the value on
the sphere. -/
theorem TQFT.map_eq_id_of_isRoundDomain [NeZero m] {D : Type*} [Category D] [MonoidalCategory D]
    [SymmetricCategory D] (Z : TQFT m D) {W : BordismB (𝕊 m) (𝕊 m)}
    {ι : W.carrier → EuclideanSpace ℝ (Fin (m + 1))} {c c₁ : EuclideanSpace ℝ (Fin (m + 1))}
    {r r₁ : ℝ} (hr₁ : 0 < r₁) (h₁ : dist c₁ c + r₁ < r)
    (h : W.IsRoundDomain ι c r (Metric.ball c₁ r₁) (roundSphere c₁ r₁)) :
    Z.map (Hom.mk W : 𝕊 m ⟶ 𝕊 m) = 𝟙 _ := by
  have hm : 0 < m := Nat.pos_of_neZero m
  obtain ⟨V, hV, hVr⟩ := (ballModel hm).exists_realises_id (by omega : 2 ≤ m + 1)
    (by linarith [dist_nonneg (x := c₁) (y := c)]) hr₁ h₁
  rw [show (ballModel hm).boundary (hom c₁ r₁) = roundSphere c₁ r₁ from
    funext fun z => ballModel_boundary hm _ z] at hVr
  rw [((exists_isRoundDomain_iff hm).1 ⟨ι, h⟩).mk_eq_mk hVr, hV]
  exact Z.map_id _

/-- **The local operators of a topological field theory are locally constant.**  Let `Z` be a
symmetric monoidal functor on the bordisms of dimension `m + 1 ≥ 2`, with values in modules.  There
is a prefactorization algebra `F` on `ℝ^(m + 1)`, locally constant on balls, whose value on every
open ball is the value `Z(S^m)` on the sphere, in degree zero, and whose structure maps for open
balls are the values of `Z` on bordisms: the unit is that of the closed ball, the map of an
inclusion that of the ball without the smaller one, and the product of two disjoint balls inside a
third that of this ball without the two. -/
theorem TQFT.exists_isLocallyConstantOnBalls [NeZero m] {k : Type u} [CommRing k]
    (Z : TQFT m (ModuleCat.{u} k)) :
    ∃ (F : PrefactorizationAlgebra.{u} k (EuclideanSpace ℝ (Fin (m + 1))))
      (e : ∀ c r, Z.obj (𝕊 m) ≃ₗ[k] (F.obj (openBall c r)).X 0),
      F.IsLocallyConstantOnBalls ∧
      (∀ c r p, p ≠ 0 → Subsingleton ((F.obj (openBall c r)).X p)) ∧
      (∀ c r, 0 < r →
        (∃ (W : BordismB (ClosedOrientedManifold.empty m) (𝕊 m)) (ι : _),
          W.IsRoundDomain ι c r ∅ isEmptyElim) ∧
        ∀ (W : BordismB (ClosedOrientedManifold.empty m) (𝕊 m)) (ι : _),
          W.IsRoundDomain ι c r ∅ isEmptyElim →
            e c r ((ε Z.toFunctor ≫ Z.map (Hom.mk W :
              𝟙_ (ClosedOrientedManifold m) ⟶ 𝕊 m)).hom (1 : k)) =
                (F.extend bot_le).f 0 F.one) ∧
      (∀ c r c₁ r₁, 0 < r₁ → dist c₁ c + r₁ < r → ∀ h : openBall c₁ r₁ ≤ openBall c r,
        (∃ (W : BordismB (𝕊 m) (𝕊 m)) (ι : _),
          W.IsRoundDomain ι c r (Metric.ball c₁ r₁) (roundSphere c₁ r₁)) ∧
        ∀ (W : BordismB (𝕊 m) (𝕊 m)) (ι : _),
          W.IsRoundDomain ι c r (Metric.ball c₁ r₁) (roundSphere c₁ r₁) → ∀ x,
            e c r ((Z.map (Hom.mk W : 𝕊 m ⟶
              𝕊 m)).hom x) = (F.extend h).f 0 (e c₁ r₁ x)) ∧
      ∀ c r c₁ r₁ c₂ r₂, 0 < r₁ → 0 < r₂ → dist c₁ c + r₁ < r → dist c₂ c + r₂ < r →
        r₁ + r₂ < dist c₁ c₂ → ∀ (h₁ : openBall c₁ r₁ ≤ openBall c r)
          (h₂ : openBall c₂ r₂ ≤ openBall c r) (hd : Disjoint (openBall c₁ r₁) (openBall c₂ r₂)),
        (∃ (W : BordismB ((𝕊 m).sum (𝕊 m))
            (𝕊 m)) (ι : _),
          W.IsRoundDomain ι c r (Metric.ball c₁ r₁ ∪ Metric.ball c₂ r₂)
            (Sum.elim (roundSphere c₁ r₁) (roundSphere c₂ r₂))) ∧
        ∀ (W : BordismB ((𝕊 m).sum (𝕊 m))
            (𝕊 m)) (ι : _),
          W.IsRoundDomain ι c r (Metric.ball c₁ r₁ ∪ Metric.ball c₂ r₂)
            (Sum.elim (roundSphere c₁ r₁) (roundSphere c₂ r₂)) → ∀ x y,
              e c r ((μ Z.toFunctor _ _ ≫ Z.map (Hom.mk W :
                𝕊 m ⊗ 𝕊 m ⟶
                  𝕊 m)).hom (x ⊗ₜ[k] y)) =
                F.mul h₁ h₂ hd (zero_add 0) (e c₁ r₁ x) (e c₂ r₂ y) := by
  have hm : 0 < m := Nat.pos_of_neZero m
  have hn : 2 ≤ m + 1 := by omega
  obtain ⟨B, κ, hB⟩ := _root_.HandleCalculus.exists_standardBall hm
  obtain ⟨P, κ', hP⟩ := _root_.HandleCalculus.exists_standardBallMinusTwoBalls hm
  obtain ⟨A, _, _, φ, hone, hmul, -⟩ := Z.exists_localOperatorAlgebra
  let D := constantData (EuclideanSpace ℝ (Fin (m + 1))) k A
  have h0 : (⊤ : Submodule k D.E) = D.S ⊥ 0 := (constantData_zero ⊥).symm
  let i : A ≃ₗ[k] D.S ⊥ 0 := (Submodule.topEquiv (R := k) (M := D.E)).symm.trans
    (LinearEquiv.ofEq _ _ h0)
  have hbd : ∀ c r, (ballModel hm).boundary (hom c r) = roundSphere c r := fun c r =>
    funext fun z => ballModel_boundary hm _ z
  refine ⟨D.algebra, fun c r => φ.trans i, ?_, fun c r p hp => ?_, fun c r hr => ?_,
    fun c r c₁ r₁ hr₁ h₁ h => ?_, fun c r c₁ r₁ c₂ r₂ hr₁ hr₂ h₁ h₂ hd hU hV hUV => ?_⟩
  · intro c c' r r' _ _ h
    have : ∀ p, IsIso ((D.algebra.extend h).f p) := fun p =>
      ⟨ModuleCat.ofHom LinearMap.id, by ext x; rfl, by ext x; rfl⟩
    have := HomologicalComplex.Hom.isIso_of_components (D.algebra.extend h)
    infer_instance
  · have h0 : D.S (openBall c r) p = ⊥ := constantData_of_ne _ hp
    show Subsingleton (D.S (openBall c r) p)
    rw [h0]
    infer_instance
  · have hW := ((realises_of_isStandardBall hm hB).map_emb (isEmb_hom c hr)).congr
      (S' := Metric.closedBall c r \ ∅) (a' := isEmptyElim)
      (b' := (ballModel hm).boundary (hom c r))
      (by rw [Set.sdiff_empty, (isRound_hom c hr).image_closedBall])
      (funext fun x => isEmptyElim x) ((ballModel hm).lift_comp_boundary fun v _ => rfl)
    refine ⟨⟨B, (exists_isRoundDomain_iff hm).2 hW⟩, fun W ι h => Subtype.ext ?_⟩
    rw [((exists_isRoundDomain_iff hm).1 ⟨ι, h⟩).mk_eq_mk hW]
    exact hone B κ hB
  · have hr : 0 < r := by linarith [dist_nonneg (x := c₁) (y := c)]
    obtain ⟨V, hV, hVr⟩ := (ballModel hm).exists_realises_id hn hr hr₁ h₁
    rw [hbd c₁ r₁] at hVr
    refine ⟨⟨V, (exists_isRoundDomain_iff hm).2 hVr⟩, fun W ι h x => Subtype.ext ?_⟩
    rw [Z.map_eq_id_of_isRoundDomain hr₁ h₁ h]
    rfl
  · have hr : 0 < r := by linarith [dist_nonneg (x := c₁) (y := c)]
    have hPr := (ballModel hm).realises_pants hn (realises_of_isStandardBallMinusTwoBalls hm hP) hr
      hr₁ hr₂ h₁ h₂ hd
    rw [hbd c₁ r₁, hbd c₂ r₂] at hPr
    refine ⟨⟨P, (exists_isRoundDomain_iff hm).2 hPr⟩, fun W ι h x y => Subtype.ext ?_⟩
    rw [((exists_isRoundDomain_iff hm).1 ⟨ι, h⟩).mk_eq_mk hPr]
    exact hmul P κ' hP x y

end BordismB
