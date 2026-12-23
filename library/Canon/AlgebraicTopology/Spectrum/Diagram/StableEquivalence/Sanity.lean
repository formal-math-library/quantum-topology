import Canon.AlgebraicTopology.Spectrum.Diagram.StableEquivalence
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.Topology.Connected.TotallyDisconnected
import Canon.Models.DiagramSpectrumLoopModels

section

open CategoryTheory OnePoint Real

noncomputable section

universe u

namespace MatrixGroupSpectrum.StableEquivalenceSanity

variable {G : ∀ n : ℕ, Submonoid (Matrix (Fin n) (Fin n) ℝ)}

/-- The trivial `D`-spectrum: every level a point. -/
def trivialSpectrum (G : ∀ n : ℕ, Submonoid (Matrix (Fin n) (Fin n) ℝ)) :
    MatrixGroupSpectrum.{0} ℝ G where
  X _ := PUnit
  base _ := PUnit.unit
  act _ _ x := x
  σ _ _ _ _ _ _ := PUnit.unit
  act_one _ _ := rfl
  act_mul _ _ _ _ := rfl
  act_base _ _ := rfl
  continuous_act _ := continuous_snd
  continuous_σ _ _ _ _ := continuous_const
  σ_base _ _ _ _ _ := rfl
  σ_infty _ _ _ _ _ := rfl
  σ_zero _ _ := rfl
  σ_assoc _ _ _ _ _ _ _ _ _ _ := rfl
  σ_equivariant _ _ _ _ _ _ _ _ _ _ := rfl

open unitInterval

theorem homotopyGroupMap_comp {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] (f : C(A, B)) (g : C(B, C)) (k : ℕ) (a : A) :
    (g.comp f).homotopyGroupMap k a = g.homotopyGroupMap k (f a) ∘ f.homotopyGroupMap k a := by
  funext x
  obtain ⟨p⟩ := x
  rfl

theorem isWeakHomotopyEquiv_comp {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] {f : C(A, B)} {g : C(B, C)} (hf : f.IsWeakHomotopyEquiv)
    (hg : g.IsWeakHomotopyEquiv) : (g.comp f).IsWeakHomotopyEquiv := by
  refine ⟨?_, fun k a => ?_⟩
  · convert hg.1.comp hf.1 using 1
    funext x
    obtain ⟨x⟩ := x
    rfl
  · change Function.Bijective ((g.comp f).homotopyGroupMap k a)
    rw [homotopyGroupMap_comp]
    exact (hg.2 k (f a)).comp (hf.2 k a)

theorem isWeakHomotopyEquiv_of_inverse {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] (f : C(A, B)) (g : C(B, A)) (hgf : ∀ x, g (f x) = x)
    (hfg : ∀ y, f (g y) = y) : f.IsWeakHomotopyEquiv := by
  refine ⟨⟨?_, ?_⟩, fun k a => ⟨?_, ?_⟩⟩
  · rintro ⟨x⟩ ⟨y⟩ h
    obtain ⟨γ⟩ := Quotient.exact h
    exact Quotient.sound ⟨(γ.map g.continuous).cast (hgf x).symm (hgf y).symm⟩
  · rintro ⟨y⟩
    exact ⟨ZerothHomotopy.mk (g y), congrArg ZerothHomotopy.mk (hfg y)⟩
  · rintro ⟨p⟩ ⟨q⟩ h
    obtain ⟨H⟩ := Quotient.exact h
    refine Quotient.sound ⟨(H.compContinuousMap g).cast ?_ ?_⟩ <;>
      exact ContinuousMap.ext fun t => hgf _
  · rintro ⟨p⟩
    exact ⟨Quot.mk _ ⟨g.comp p.1, fun t ht => (congrArg g (p.2 t ht)).trans (hgf a)⟩,
      congrArg (Quot.mk _) (GenLoop.ext _ _ fun t => hfg _)⟩

theorem isWeakHomotopyEquiv_homeomorph {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] (h : A ≃ₜ B) : (h : C(A, B)).IsWeakHomotopyEquiv :=
  isWeakHomotopyEquiv_of_inverse _ (h.symm : C(B, A)) h.symm_apply_apply h.apply_symm_apply

/-- A weak homotopy equivalence `f` with `f a = b` is bijective on `πₖ(A, a) → πₖ(B, b)`. -/
theorem bijective_of_isWeakHomotopyEquiv {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] {f : C(A, B)} (hf : f.IsWeakHomotopyEquiv) (k : ℕ) (a : A)
    (b : B) (hb : f a = b) : Function.Bijective (Quotient.map'
      (s₁ := GenLoop.Homotopic.setoid (Fin k) a) (s₂ := GenLoop.Homotopic.setoid (Fin k) b)
      (fun p => (⟨f.comp p.1, fun t ht => (congrArg f (p.2 t ht)).trans hb⟩ :
        GenLoop (Fin k) B b)) fun _ _ ⟨H⟩ => ⟨H.compContinuousMap f⟩) := by
  subst hb
  exact hf.2 k a

local instance {Y : Type*} [TopologicalSpace Y] [Subsingleton Y] (k : ℕ) (y : Y) :
    Subsingleton (HomotopyGroup (Fin k) Y y) :=
  ⟨by rintro ⟨p⟩ ⟨q⟩; exact congrArg (Quot.mk _) (GenLoop.ext _ _ fun _ => Subsingleton.elim _ _)⟩

/-- Non-instance: `∅ → ∗` is not a weak homotopy equivalence of `TopCat` (bijective on every
`πₖ(∅, a)` vacuously, but not on `π₀`). Catches a definition quantifying only over basepoints of
the source.
Catalogue: ht-def-spectrum-10. -/
theorem not_isWeakHomotopyEquivalence_empty : ¬ TopCat.weakHomotopyEquivalences
    (TopCat.ofHom (ContinuousMap.const Empty PUnit.unit) : TopCat.of Empty ⟶ TopCat.of PUnit) :=
  fun h => by
    obtain ⟨x, _⟩ := h.1.2 (ZerothHomotopy.mk PUnit.unit)
    obtain ⟨e⟩ := x
    exact e.elim

/-- Non-instance: `Bool → ∗` is not a weak homotopy equivalence of `TopCat` (`π₀` is not
injective). Catches a definition testing only `πₖ` for `k ≥ 1`.
Catalogue: ht-def-spectrum-10. -/
theorem not_isWeakHomotopyEquivalence_bool : ¬ TopCat.weakHomotopyEquivalences
    (TopCat.ofHom (ContinuousMap.const Bool PUnit.unit) : TopCat.of Bool ⟶ TopCat.of PUnit) := by
  intro h
  have hq : ZerothHomotopy.mk false = ZerothHomotopy.mk true := h.1.1 rfl
  obtain ⟨γ⟩ := Quotient.exact hq
  have := PreconnectedSpace.constant inferInstance (f := fun t : I => γ t) γ.continuous
    (x := 0) (y := 1)
  exact Bool.false_ne_true (γ.source.symm.trans (this.trans γ.target))

/-- Degenerate `V = W` (`m = 0`): `σ̃ : Xₙ → Ω⁰Xₙ` is a weak homotopy equivalence (inverse
`ω ↦ ω(0)`, by `σ(x, 0) = x`). Catches an adjoint structure map not built from `σ`.
Catalogue: ht-def-spectrum-10. -/
theorem adjointStructureMap_zero_isWeakHomotopyEquivalence (X : MatrixGroupSpectrum.{u} ℝ G)
    (n : ℕ) : (X.adjointStructureMap n 0).IsWeakHomotopyEquiv := by
  refine isWeakHomotopyEquiv_of_inverse _
    ⟨fun ω => ω.1 ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)),
      (continuous_eval_const _).comp continuous_subtype_val⟩
    (fun x => X.σ_zero n x) fun ω => Subtype.ext (ContinuousMap.ext fun v => ?_)
  induction v using OnePoint.rec with
  | infty => exact (X.σ_infty n 0 _ rfl _).trans ω.2.symm
  | coe w => rw [Subsingleton.elim w 0]; exact X.σ_zero n _

/-- Degenerate: every adjoint structure map `σ̃ : Xₙ → ΩᵐXₙ₊ₘ` of the trivial `D`-spectrum is a
weak homotopy equivalence, so the trivial `D`-spectrum is an Ω-spectrum.
Catalogue: ht-def-spectrum-10. -/
theorem trivialSpectrum_adjointStructureMap_isWeakHomotopyEquiv (n m : ℕ) :
    ((trivialSpectrum G).adjointStructureMap n m).IsWeakHomotopyEquiv :=
  haveI : ∀ k, Subsingleton ((trivialSpectrum G).X k) := fun _ => ⟨fun _ _ => rfl⟩
  haveI : Subsingleton (SphereLoopSpace m ((trivialSpectrum G).base (n + m))) :=
    ⟨fun _ _ => Subtype.ext (ContinuousMap.ext fun _ => Subsingleton.elim _ _)⟩
  isWeakHomotopyEquiv_of_inverse _ (ContinuousMap.const _ PUnit.unit) (fun _ => rfl)
    fun _ => Subsingleton.elim _ _

/-- The suspension coordinate is not constant: `c(1/2) ≠ ∞`. Catches a constant (degree zero)
or doubled (degree two) loop `c`.
Catalogue: ht-def-stable-weak-equivalence. -/
theorem suspensionCoordinate_half_ne_infty :
    suspensionCoordinate.1 ⟨1 / 2, by norm_num, by norm_num⟩ ≠ ∞ := by
  intro h
  change OnePoint.equivUnitCircle.symm ⟨Complex.orthonormalBasisOneI.repr
    ((Circle.exp (2 * π * (1 / 2 : ℝ)) : ℂ) *
      Complex.orthonormalBasisOneI.repr.symm (OnePoint.equivUnitCircle ∞)), _⟩ = ∞ at h
  rw [Homeomorph.symm_apply_eq] at h
  have h2 := congrArg (fun v => Complex.orthonormalBasisOneI.repr.symm v.1) h
  simp only [LinearIsometryEquiv.symm_apply_apply] at h2
  have hw : Complex.orthonormalBasisOneI.repr.symm (OnePoint.equivUnitCircle ∞ :
      EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h0 => by
    have h1 := norm_eq_of_mem_sphere (OnePoint.equivUnitCircle ∞)
    rw [← LinearIsometryEquiv.norm_map Complex.orthonormalBasisOneI.repr.symm, h0,
      norm_zero] at h1
    exact zero_ne_one h1
  have h3 := (mul_eq_right₀ hw).1 h2
  rw [show 2 * π * (1 / 2 : ℝ) = π by ring, Circle.coe_eq_one] at h3
  exact Circle.exp_pi_ne_one h3

/-- `λ_n` carries the unit `S¹ → (F_{n+1}S¹)ₙ₊₁` to `v ↦ σ(η(1), v)`, `1 ∈ S⁰` the non-base point.
Catches `η(∞)` (the basepoint) in place of `η(1)`.
Catalogue: ht-con-the-map-n-f-n-1-s-1-f-n-s-0. -/
theorem lambda_unit {n : ℕ} (P : FreeOnSphere.{u} G (n + 1) 1) (Q : FreeOnSphere.{u} G n 0)
    (v : OnePoint (Fin 1 → ℝ)) : (lambda P Q).f (n + 1) (P.unit v) =
      Q.obj.σ n 1 (n + 1) rfl (Q.unit ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))) v :=
  P.lift_unit _ _ v

/-- `λ_n` is the only map with that value on the unit. Catches a free spectrum without
uniqueness of extensions.
Catalogue: ht-con-the-map-n-f-n-1-s-1-f-n-s-0. -/
theorem eq_lambda {n : ℕ} (P : FreeOnSphere.{u} G (n + 1) 1) (Q : FreeOnSphere.{u} G n 0)
    (φ : P.obj ⟶ Q.obj) (hφ : ∀ v, φ.f (n + 1) (P.unit v) =
      Q.obj.σ n 1 (n + 1) rfl (Q.unit ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))) v) :
    φ = lambda P Q :=
  P.lift_unique _ _ φ hφ

/-- Postcomposition: `λ_n ≫ g : F_{n+1}S¹ → Y` is adjoint to `v ↦ σ(g(η(1)), v)` (uses that `g`
commutes with `σ`). Catches `η(∞)` in place of `η(1)` and a `λ_n` not built from `σ`.
Catalogue: ht-con-the-map-n-f-n-1-s-1-f-n-s-0. -/
theorem lambda_comp {n : ℕ} (P : FreeOnSphere.{u} G (n + 1) 1) (Q : FreeOnSphere.{u} G n 0)
    {Y : MatrixGroupSpectrum.{u} ℝ G} (g : Q.obj ⟶ Y) :
    lambda P Q ≫ g = P.lift ⟨fun v => Y.σ n 1 (n + 1) rfl
      (g.f n (Q.unit ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)))) v,
        (Y.continuous_σ n 1 _ rfl).comp (continuous_const.prodMk continuous_id)⟩
      (Y.σ_infty n 1 _ rfl _) :=
  P.lift_unique _ _ _ fun v => by
    change g.f (n + 1) ((lambda P Q).f (n + 1) (P.unit v)) = _
    rw [lambda_unit]
    exact g.f_σ n 1 (n + 1) rfl _ v

/-- Independence of the free objects: unit-compatible isomorphisms `F_{n+1}S¹ ≅ F'_{n+1}S¹` and
`F_nS⁰ ≅ F'_nS⁰` intertwine the two maps `λ_n`. Catches a `λ_n` depending on the chosen
free objects beyond their units.
Catalogue: ht-con-the-map-n-f-n-1-s-1-f-n-s-0. -/
theorem lambda_iso {n : ℕ} (P P' : FreeOnSphere.{u} G (n + 1) 1) (Q Q' : FreeOnSphere.{u} G n 0)
    (eP : P.obj ≅ P'.obj) (eQ : Q.obj ≅ Q'.obj) (hP : ∀ v, eP.hom.f (n + 1) (P.unit v) = P'.unit v)
    (hQ : ∀ v, eQ.hom.f n (Q.unit v) = Q'.unit v) :
    eP.hom ≫ lambda P' Q' = lambda P Q ≫ eQ.hom := by
  rw [lambda_comp]
  refine P.lift_unique _ _ _ fun v => ?_
  change (lambda P' Q').f (n + 1) (eP.hom.f (n + 1) (P.unit v)) = _
  rw [hP, lambda_unit]
  change _ = Q'.obj.σ n 1 (n + 1) rfl (eQ.hom.f n (Q.unit _)) v
  rw [hQ]

/-- For an Ω-spectrum `E`, `λ^* : E → RE` is a level equivalence. Catches `R` without
the law identifying `λ^*` levelwise with `σ̃`.
Catalogue: ht-con-the-functor-r-and-its-iterates-r-n. -/
theorem lambdaStar_level_of_omega (R : ShiftedLoopFunctor.{u} G)
    {E : MatrixGroupSpectrum.{u} ℝ G}
    (hE : ∀ n m, (E.adjointStructureMap n m).IsWeakHomotopyEquiv) :
    levelWeakHomotopyEquivalences (R.lambdaStar.app E) := by
  intro i
  have key : (⟨(R.lambdaStar.app E).f i, (R.lambdaStar.app E).continuous_f i⟩ :
      C(E.X i, (R.obj.obj E).X i)) =
      ((R.levelHomeo E i).symm : C(_, _)).comp (E.adjointStructureMap i 1) :=
    ContinuousMap.ext fun x => ((R.levelHomeo E i).symm_apply_eq.2
      (R.levelHomeo_lambdaStar E i x).symm).symm
  have := isWeakHomotopyEquiv_comp (hE i 1)
    (isWeakHomotopyEquiv_homeomorph (R.levelHomeo E i).symm)
  rw [← key] at this
  exact this

/-- `R⁰ = 𝟭`. Catches an off-by-one iterate.
Catalogue: ht-con-the-functor-r-and-its-iterates-r-n. -/
theorem iter_zero_obj (R : ShiftedLoopFunctor.{u} G) (X : MatrixGroupSpectrum.{u} ℝ G) :
    (R.iter 0).obj X = X :=
  rfl

/-- `R¹ = R`, and `R⁰λ^* = λ^*`. Catches an off-by-one iterate.
Catalogue: ht-con-the-functor-r-and-its-iterates-r-n. -/
theorem iter_one_obj (R : ShiftedLoopFunctor.{u} G) (X : MatrixGroupSpectrum.{u} ℝ G) :
    (R.iter 1).obj X = R.obj.obj X ∧ (R.iterLambda 0).app X = R.lambdaStar.app X :=
  ⟨rfl, rfl⟩

/-- Under `(R²X)ₘ ≅ Ω(RX)ₘ₊₁` and `(RX)ₘ₊₁ ≅ ΩXₘ₊₂`, `(Rλ^*)ₘ` is `Ωσ̃ₘ₊₁`: the case `n = 2` of
`(RⁿX)ₘ ≅ ΩⁿXₘ₊ₙ`. Catches `R` without the naturality law for its level homeomorphisms.
Catalogue: ht-con-the-functor-r-and-its-iterates-r-n. -/
theorem levelHomeo_iterLambda_one (R : ShiftedLoopFunctor.{u} G)
    (X : MatrixGroupSpectrum.{u} ℝ G) (m : ℕ) (ω : (R.obj.obj X).X m)
    (s : OnePoint (Fin 1 → ℝ)) :
    R.levelHomeo X (m + 1)
      ((R.levelHomeo (R.obj.obj X) m (((R.iterLambda 1).app X).f m ω)).1 s) =
      X.adjointStructureMap (m + 1) 1 ((R.levelHomeo X m ω).1 s) := by
  have h := congrArg (fun g : C(_, _) => g s) (R.levelHomeo_natural (R.lambdaStar.app X) m ω)
  exact (congrArg (R.levelHomeo X (m + 1)) h).trans (R.levelHomeo_lambdaStar X (m + 1) _)

/-- In the reduced telescope every stage's basepoint is the basepoint. Catches the unreduced
telescope.
Catalogue: ht-con-the-functor-q-stable-replacement-telescope-of-the-r-n. -/
theorem reducedMappingTelescope_base {A : ℕ → Type u} [∀ n, TopologicalSpace (A n)]
    (a : ∀ n, A n) (f : ∀ n, C(A n, A (n + 1))) (j : ℕ) (t : I) :
    (Quot.mk _ ⟨j, (a j, t)⟩ : ContinuousMap.ReducedMappingTelescope a f) =
      Quot.mk _ ⟨0, (a 0, 0)⟩ :=
  Quot.sound (Or.inr ⟨rfl, rfl⟩)

theorem reducedMappingTelescope_mk_zero_injective {A : ℕ → Type u}
    [∀ n, TopologicalSpace (A n)] (a : ∀ n, A n) (f : ∀ n, C(A n, A (n + 1))) {x y : A 0}
    (h : (Quot.mk _ ⟨0, (x, 0)⟩ : ContinuousMap.ReducedMappingTelescope a f) =
      Quot.mk _ ⟨0, (y, 0)⟩) : x = y := by
  classical
  let g : (Σ n, A n × I) → Option (A 0) := fun
    | ⟨0, (z, t)⟩ => if t = 0 ∧ z ≠ a 0 then Option.some z else none
    | ⟨_ + 1, _⟩ => none
  have h10 : (1 : I) ≠ 0 := fun e => one_ne_zero (congrArg Subtype.val e)
  have hg : ∀ p q, (∃ n x, p = ⟨n, (x, 1)⟩ ∧ q = ⟨n + 1, (f n x, 0)⟩) ∨
      (p.2.1 = a p.1 ∧ q.2.1 = a q.1) → g p = g q := by
    rintro p q (⟨n, c, rfl, rfl⟩ | ⟨h1, h2⟩)
    · cases n with
      | zero => simp only [ne_eq, h10, false_and, ↓reduceIte, Nat.reduceAdd, g]
      | succ k => rfl
    · rcases p with ⟨_ | n, z, t⟩ <;> rcases q with ⟨_ | m, w, s⟩ <;>
        simp_all only [ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false,
          and_false, ↓reduceIte, g]
  have := congrArg (Quot.lift g hg) h
  by_cases hx : x = a 0 <;> by_cases hy : y = a 0 <;>
    simp_all only [ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false, and_false,
      ↓reduceIte, and_self, reduceCtorEq, Option.some.injEq, g]

/-- `ι : X → QX` is injective at every level (`X` sits in `QX` as the start of the telescope).
Catches `ι` collapsing `X` to the basepoint.
Catalogue: ht-con-the-functor-q-stable-replacement-telescope-of-the-r-n. -/
theorem StableReplacement.ι_injective {R : ShiftedLoopFunctor.{u} G} (Q : StableReplacement R)
    (X : MatrixGroupSpectrum.{u} ℝ G) (m : ℕ) : Function.Injective ((Q.ι.app X).f m) :=
  fun x y hxy => by
    have := congrArg (Q.levelHomeo X m) hxy
    rw [Q.levelHomeo_ι, Q.levelHomeo_ι] at this
    exact reducedMappingTelescope_mk_zero_injective (fun j => ((R.iter j).obj X).base m)
      (fun j => ⟨((R.iterLambda j).app X).f m, ((R.iterLambda j).app X).continuous_f m⟩) this

/-- `φ₂ₙ[x, y] = μ(x, y)`. Catches a `φ₂ₙ` not induced by both factors of `μ`.
Catalogue: ht-con-comparison-weak-map-ux-uy-u-x-s-y-between-the-naive-and-d-sp. -/
theorem Pairing.comparisonEven_mk {X Y Z : MatrixGroupSpectrum.{u} ℝ G} (P : Pairing X Y Z)
    (n : ℕ) (x : X.X n) (y : Y.X n) :
    P.comparisonEven n (Quot.mk _ (x, y)) = P.μ n n x y :=
  rfl

/-- `φ₂ₙ₊₁` is based at both ends of the suspension coordinate: `φ₂ₙ₊₁[w, 0] = φ₂ₙ₊₁[w, 1] = ∗`.
Catches a suspension coordinate `c` that is not a loop at `∞`.
Catalogue: ht-con-comparison-weak-map-ux-uy-u-x-s-y-between-the-naive-and-d-sp. -/
theorem Pairing.comparisonOdd_zero_one {X Y Z : MatrixGroupSpectrum.{u} ℝ G} (P : Pairing X Y Z)
    (n : ℕ) (w : SmashProduct (X.base n) (Y.base n)) :
    P.comparisonOdd n (Quot.mk _ (w, 0)) = Z.base _ ∧
      P.comparisonOdd n (Quot.mk _ (w, 1)) = Z.base _ := by
  refine ⟨?_, ?_⟩
  · change Z.σ (n + n) 1 _ rfl _ (suspensionCoordinate.1 0) = _
    rw [suspensionCoordinate.2.1]
    exact Z.σ_infty _ _ _ _ _
  · change Z.σ (n + n) 1 _ rfl _ (suspensionCoordinate.1 1) = _
    rw [suspensionCoordinate.2.2]
    exact Z.σ_infty _ _ _ _ _

/-- Postcomposing a pairing `X, Y → Z` with `g : Z ⟶ Z'`. -/
def Pairing.postcomp {X Y Z Z' : MatrixGroupSpectrum.{u} ℝ G} (P : Pairing X Y Z) (g : Z ⟶ Z') :
    Pairing X Y Z' where
  μ p q x y := g.f (p + q) (P.μ p q x y)
  continuous_μ p q := (g.continuous_f _).comp (P.continuous_μ p q)
  μ_base p q x y := ⟨(congrArg (g.f _) (P.μ_base p q x y).1).trans (g.f_base _),
    (congrArg (g.f _) (P.μ_base p q x y).2).trans (g.f_base _)⟩
  μ_act p q A B C hC x y := (congrArg (g.f _) (P.μ_act p q A B C hC x y)).trans (g.f_act _ _ _)
  σ_μ p q r x y v := (g.f_σ _ _ _ _ _ _).symm.trans (congrArg (g.f _) (P.σ_μ p q r x y v))
  μ_σ p q r C hC x y v := (congrArg (g.f _) (P.μ_σ p q r C hC x y v)).trans
    ((g.f_act _ _ _).trans (congrArg (Z'.act _ C) (g.f_σ _ _ _ _ _ _)))

/-- Naturality in the target: `φ` of `g ∘ μ` is `g ∘ φ` in both parities. Catches a `φ₂ₙ₊₁` not
built from the structure maps of `Z` (so not carried along by maps of `D`-spectra).
Catalogue: ht-con-comparison-weak-map-ux-uy-u-x-s-y-between-the-naive-and-d-sp. -/
theorem Pairing.comparison_postcomp {X Y Z Z' : MatrixGroupSpectrum.{u} ℝ G} (P : Pairing X Y Z)
    (g : Z ⟶ Z') (n : ℕ) :
    (∀ w, (Pairing.postcomp P g).comparisonEven n w = g.f _ (P.comparisonEven n w)) ∧
      ∀ w, (Pairing.postcomp P g).comparisonOdd n w = g.f _ (P.comparisonOdd n w) := by
  refine ⟨fun w => ?_, fun w => ?_⟩
  · obtain ⟨⟨x, y⟩⟩ := w
    rfl
  · obtain ⟨⟨w, t⟩⟩ := w
    obtain ⟨⟨x, y⟩⟩ := w
    exact (g.f_σ _ _ _ _ _ _).symm

end MatrixGroupSpectrum.StableEquivalenceSanity

open CategoryTheory OnePoint Filter Topology

noncomputable section

namespace MatrixGroupSpectrum.SpherePairingModel

/-- A map `OnePoint X × OnePoint Y → OnePoint Z` extending a continuous `f`, with `∞`
absorbing, is continuous once `f`-preimages of compact sets lie in closed compact sets.
Witness: uncited. -/
theorem continuous_prod_of_proper {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {F : OnePoint X × OnePoint Y → OnePoint Z}
    {f : X × Y → Z} (hf : Continuous f)
    (hF : ∀ (x : X) (y : Y), F ((x : OnePoint X), (y : OnePoint Y)) = f (x, y))
    (hF₁ : ∀ y, F (∞, y) = ∞) (hF₂ : ∀ x, F (x, ∞) = ∞)
    (hK : ∀ K : Set Z, IsCompact K → ∃ K₁ : Set X, ∃ K₂ : Set Y,
      IsClosed K₁ ∧ IsCompact K₁ ∧ IsClosed K₂ ∧ IsCompact K₂ ∧
        ∀ x y, f (x, y) ∈ K → x ∈ K₁ ∧ y ∈ K₂) :
    Continuous F := by
  rw [continuous_iff_continuousAt]
  rintro ⟨a, b⟩
  induction a using OnePoint.rec with
  | infty =>
    rw [ContinuousAt, hF₁, hasBasis_nhds_infty.tendsto_right_iff]
    rintro s ⟨-, hs⟩
    obtain ⟨K₁, K₂, hK₁c, hK₁k, -, -, hK⟩ := hK s hs
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
      (hasBasis_nhds_infty.mem_of_mem ⟨hK₁c, hK₁k⟩)]
    rintro ⟨a', b'⟩ ha
    induction a' using OnePoint.rec with
    | infty => exact Or.inr (hF₁ b')
    | coe x =>
      induction b' using OnePoint.rec with
      | infty => exact Or.inr (hF₂ _)
      | coe y =>
        refine Or.inl ⟨f (x, y), fun h => ?_, (hF x y).symm⟩
        rcases ha with ⟨x', hx', hxx⟩ | ha
        · exact hx' (by rw [OnePoint.coe_injective hxx]; exact (hK x y h).1)
        · exact OnePoint.coe_ne_infty x ha
  | coe x =>
    induction b using OnePoint.rec with
    | infty =>
      rw [ContinuousAt, hF₂, hasBasis_nhds_infty.tendsto_right_iff]
      rintro s ⟨-, hs⟩
      obtain ⟨K₁, K₂, -, -, hK₂c, hK₂k, hK⟩ := hK s hs
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        (hasBasis_nhds_infty.mem_of_mem ⟨hK₂c, hK₂k⟩)]
      rintro ⟨a', b'⟩ hb
      induction a' using OnePoint.rec with
      | infty => exact Or.inr (hF₁ b')
      | coe x' =>
        induction b' using OnePoint.rec with
        | infty => exact Or.inr (hF₂ _)
        | coe y =>
          refine Or.inl ⟨f (x', y), fun h => ?_, (hF x' y).symm⟩
          rcases hb with ⟨y', hy', hyy⟩ | hb
          · exact hy' (by rw [OnePoint.coe_injective hyy]; exact (hK x' y h).2)
          · exact OnePoint.coe_ne_infty y hb
    | coe y =>
      have hc : ContinuousAt (F ∘ Prod.map ((↑) : X → OnePoint X) ((↑) : Y → OnePoint Y))
          (x, y) := by
        have : F ∘ Prod.map ((↑) : X → OnePoint X) ((↑) : Y → OnePoint Y) = (↑) ∘ f :=
          funext fun p => hF p.1 p.2
        rw [this]
        exact (continuous_coe.comp hf).continuousAt
      exact ((isOpenEmbedding_coe.prodMap isOpenEmbedding_coe).continuousAt_iff).mp hc

/-- The concatenation `Sⁿ ∧ Sᵐ → Sᵏ`, `(x, z) ↦ (x, z)` (`n + m = k`), `Sⁿ = (ℝⁿ)⁺`.
Witness: uncited. -/
def catσ (n m k : ℕ) (h : n + m = k) : OnePoint (Fin n → ℝ) →
    OnePoint (Fin m → ℝ) → OnePoint (Fin k → ℝ)
  | OnePoint.some x, OnePoint.some z => OnePoint.some (Fin.append x z ∘ Fin.cast h.symm)
  | _, _ => ∞

/-- `catσ` is jointly continuous.
Witness: uncited. -/
theorem continuous_catσ (n m k : ℕ) (h : n + m = k) :
    Continuous fun q : OnePoint (Fin n → ℝ) × OnePoint (Fin m → ℝ) => catσ n m k h q.1 q.2 := by
  refine continuous_prod_of_proper
    (f := fun q : (Fin n → ℝ) × (Fin m → ℝ) => Fin.append q.1 q.2 ∘ Fin.cast h.symm) ?_
    (fun _ _ => rfl) (fun y => by cases y <;> rfl) (fun x => by cases x <;> rfl) fun K hK => ?_
  · exact continuous_pi fun i => (continuous_apply _).comp
      ((Fin.continuous_append n m).comp (continuous_fst.prodMk continuous_snd))
  · have c₁ : Continuous fun y : Fin k → ℝ => fun i : Fin n => y (Fin.cast h (Fin.castAdd m i)) :=
      continuous_pi fun i => continuous_apply _
    have c₂ : Continuous fun y : Fin k → ℝ => fun j : Fin m => y (Fin.cast h (Fin.natAdd n j)) :=
      continuous_pi fun j => continuous_apply _
    refine ⟨_, _, (hK.image c₁).isClosed, hK.image c₁, (hK.image c₂).isClosed, hK.image c₂,
      fun x z hxz => ⟨⟨_, hxz, ?_⟩, ⟨_, hxz, ?_⟩⟩⟩
    · ext i
      simp
    · ext j
      simp

/-- The sequential sphere spectrum `Sⁿ = (ℝⁿ)⁺`, `σ(x, z) = (x, z)`, for `D = N`.
Witness: uncited. -/
def sphere : MatrixGroupSpectrum.{0} ℝ natGroup where
  X n := OnePoint (Fin n → ℝ)
  base _ := ∞
  act _ _ x := x
  σ := catσ
  act_one _ _ := rfl
  act_mul _ _ _ _ := rfl
  act_base _ _ := rfl
  continuous_act _ := continuous_snd
  continuous_σ := continuous_catσ
  σ_base _ _ _ _ v := by cases v <;> rfl
  σ_infty _ _ _ _ x := by cases x <;> rfl
  σ_zero n x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe x =>
      refine congrArg OnePoint.some (funext fun i => ?_)
      simp [Fin.append_right_nil]
  σ_assoc n m p k l h₁ h₂ x a b := by
    subst h₁ h₂
    induction x using OnePoint.rec with
    | infty => rfl
    | coe x =>
      refine congrArg OnePoint.some (funext fun i => ?_)
      simp [Fin.append_assoc]
  σ_equivariant n m k h A B C hC x v := by
    have hB : (B : Matrix (Fin m) (Fin m) ℝ) = 1 := Submonoid.mem_bot.1 B.2
    rw [hB]
    induction v using OnePoint.rec with
    | infty => rfl
    | coe v => simp [Matrix.one_mulVec]

/-- The pairing `𝕊, 𝕊 → 𝕊`, `μ(x, y) = (x, y) : Sᵖ ∧ S^q → S^{p+q}`.
Degenerate case: `D = N`, while the source poses `φ` for `D = Σ, I, W`; `μ_act` is `rfl` on
trivial groups and `μ_σ` binds only for `q = 0` or `r = 0`. -/
def spherePairing : Pairing sphere sphere sphere where
  μ p q x y := catσ p q (p + q) rfl x y
  continuous_μ p q := continuous_catσ p q _ rfl
  μ_base p q x y := ⟨by cases y <;> rfl, by cases x <;> rfl⟩
  μ_act p q A B C hC x y := rfl
  σ_μ p q r x y v := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe x =>
    induction y using OnePoint.rec with
    | infty => rfl
    | coe y =>
    induction v using OnePoint.rec with
    | infty => rfl
    | coe v =>
      refine congrArg OnePoint.some (funext fun i => ?_)
      simp [Fin.append_assoc]
  μ_σ p q r C hC x y v := by
    have h1 : (C : Matrix (Fin (p + r + q)) (Fin (p + r + q)) ℝ) = 1 := Submonoid.mem_bot.1 C.2
    have hqr : q = 0 ∨ r = 0 := by
      by_contra hne
      push Not at hne
      obtain ⟨hq, hr⟩ := hne
      have hτ : ((finCongr (Nat.add_comm q r)).trans finAddFlip) (⟨0, by omega⟩ : Fin (q + r)) =
          ⟨q, by omega⟩ := by
        simp only [Equiv.trans_apply, finCongr_apply, Fin.cast_mk]
        rw [finAddFlip_apply_mk_left (by omega)]
        simp
      have := congrFun (congrFun hC
        ((finSumFinEquiv.trans (finCongr (show p + (q + r) = p + r + q by omega)))
          (Sum.inr ⟨0, by omega⟩)))
        ((finSumFinEquiv.trans (finCongr (show p + (q + r) = p + r + q by omega)))
          (Sum.inr ⟨q, by omega⟩))
      rw [h1] at this
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Matrix.fromBlocks_apply₂₂] at this
      simp [hτ, hq] at this
    rcases x with _ | x <;> rcases y with _ | y <;> rcases v with _ | v <;> try rfl
    refine congrArg OnePoint.some (funext fun i => ?_)
    rcases hqr with rfl | rfl <;> simp [Fin.append_right_nil]

/-- The pairing is not constant: `μ(0, 0) = 0 ≠ ∞` in `S¹ ∧ S¹ → S²`.
Witness: uncited. -/
theorem spherePairing_μ_ne_base :
    spherePairing.μ 1 1 ((0 : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ))
      ((0 : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ)) ≠ sphere.base 2 :=
  OnePoint.coe_ne_infty _

end MatrixGroupSpectrum.SpherePairingModel

namespace MatrixGroupSpectrum.SymSpherePairingModel

open CategoryTheory OnePoint MatrixGroupSpectrum.SpherePairingModel

/-- Precomposition with a permutation of coordinates, a homeomorphism of `ℝⁿ`. -/
def permHomeo {n : ℕ} (α : Equiv.Perm (Fin n)) : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) where
  toFun v := v ∘ α
  invFun v := v ∘ α.symm
  left_inv v := funext fun i => congrArg v (α.apply_symm_apply i)
  right_inv v := funext fun i => congrArg v (α.symm_apply_apply i)
  continuous_toFun := continuous_pi fun _ => continuous_apply _
  continuous_invFun := continuous_pi fun _ => continuous_apply _

/-- An element of `Σₙ` acts continuously on `Sⁿ = (ℝⁿ)⁺`. -/
theorem continuous_map_mulVec {n : ℕ} (A : permGroup n) :
    Continuous (OnePoint.map (A : Matrix (Fin n) (Fin n) ℝ).mulVec) := by
  obtain ⟨α, hα⟩ := LoopModels.exists_eq_permMatrix A.2
  have e : (A : Matrix (Fin n) (Fin n) ℝ).mulVec = permHomeo α := by
    funext v
    rw [hα, Matrix.permMatrix_mulVec]
    rfl
  rw [e]
  exact (Homeomorph.onePointCongr (permHomeo α)).continuous

/-- The index map of the block sum `α ⊕ β` of permutations, with `Fin.append`. -/
theorem append_comp_permSum {n m k : ℕ} (h : n + m = k) (α : Equiv.Perm (Fin n))
    (β : Equiv.Perm (Fin m)) (x : Fin n → ℝ) (v : Fin m → ℝ) :
    (Fin.append x v ∘ Fin.cast h.symm) ∘ LoopModels.permSum h α β =
      Fin.append (x ∘ α) (v ∘ β) ∘ Fin.cast h.symm := by
  funext i
  simp only [Function.comp_apply, LoopModels.append_apply, Fin.val_cast,
    LoopModels.permSum_val]
  split_ifs with h1 h2 h2
  · exact congrArg x (Fin.ext rfl)
  · exact absurd (α ⟨i, h1⟩).2 h2
  · omega
  · exact congrArg v (Fin.ext (by simp only; omega))

/-- The symmetric sphere spectrum `Sⁿ = (ℝⁿ)⁺` (`D = Σ`): `Σₙ` permutes coordinates,
`σ(x, z) = (x, z)`. -/
def symSphere : MatrixGroupSpectrum.{0} ℝ permGroup where
  X n := OnePoint (Fin n → ℝ)
  base _ := ∞
  act n A := OnePoint.map (A : Matrix (Fin n) (Fin n) ℝ).mulVec
  σ := catσ
  act_one n x := by
    induction x using OnePoint.rec <;>
      simp only [OneMemClass.coe_one, OnePoint.map_infty, OnePoint.map_some, Matrix.one_mulVec]
  act_mul n A B x := by
    induction x using OnePoint.rec <;>
      simp only [Submonoid.coe_mul, OnePoint.map_infty, OnePoint.map_some, Matrix.mulVec_mulVec]
  act_base _ _ := rfl
  continuous_act n := continuous_prod_of_discrete_left.2 fun A => continuous_map_mulVec A
  continuous_σ := continuous_catσ
  σ_base _ _ _ _ v := by cases v <;> rfl
  σ_infty _ _ _ _ x := by cases x <;> rfl
  σ_zero n x := sphere.σ_zero n x
  σ_assoc n m p k l h₁ h₂ x a b := sphere.σ_assoc n m p k l h₁ h₂ x a b
  σ_equivariant n m k h A B C hC x v := by
    obtain ⟨α, hα⟩ := LoopModels.exists_eq_permMatrix A.2
    obtain ⟨β, hβ⟩ := LoopModels.exists_eq_permMatrix B.2
    have hC' : (C : Matrix (Fin k) (Fin k) ℝ) = (LoopModels.permSum h α β).permMatrix ℝ := by
      rw [hC, ← LoopModels.blockMatrix_permMatrix, ← hα, ← hβ]
    rcases x with _ | x <;> rcases v with _ | v
    · rfl
    · rfl
    · rfl
    · change OnePoint.some _ = OnePoint.some _
      refine congrArg OnePoint.some ?_
      rw [hC', hα, hβ, Matrix.permMatrix_mulVec, Matrix.permMatrix_mulVec,
        Matrix.permMatrix_mulVec, append_comp_permSum]

/-- The block permutation `χ_{q,r}` of `ℝ^q ⊕ ℝʳ ≅ ℝʳ ⊕ ℝ^q`, read on indices. -/
theorem chi_val (q r : ℕ) (j : Fin (q + r)) :
    ((((finCongr (Nat.add_comm q r)).trans finAddFlip) j : Fin (q + r)) : ℕ) =
      if (j : ℕ) < r then j + q else j - r := by
  obtain ⟨j, hj⟩ := j
  simp only [Equiv.trans_apply, finCongr_apply, Fin.cast_mk]
  split_ifs with h
  · rw [finAddFlip_apply_mk_left h]
    exact Nat.add_comm q j
  · rw [finAddFlip_apply_mk_right (by omega) (by omega)]

/-- Concatenation in the other order is concatenation followed by `1 ⊕ χ_{q,r}`. -/
theorem append_comp_permSum_chi {p q r : ℕ} (x : Fin p → ℝ) (y : Fin q → ℝ) (v : Fin r → ℝ) :
    (Fin.append (Fin.append x y ∘ Fin.cast (rfl : p + q = p + q).symm) v ∘
      Fin.cast (show p + q + r = p + r + q by omega).symm) ∘
        LoopModels.permSum (show p + (q + r) = p + r + q by omega) 1
          ((finCongr (Nat.add_comm q r)).trans finAddFlip) =
      Fin.append (Fin.append x v ∘ Fin.cast (rfl : p + r = p + r).symm) y ∘
        Fin.cast (rfl : p + r + q = p + r + q).symm := by
  funext i
  simp only [Function.comp_apply, LoopModels.append_apply, Fin.val_cast,
    LoopModels.permSum_val, Equiv.Perm.coe_one, id_eq, chi_val]
  split_ifs <;> (try split) <;> first
    | omega
    | exact congrArg x (Fin.ext (by omega))
    | exact congrArg y (Fin.ext (by simp only; omega))
    | exact congrArg v (Fin.ext (by simp only; omega))

/-- Example: the pairing `𝕊, 𝕊 → 𝕊` of symmetric sphere spectra (`D = Σ`, one of the kinds for
which the source poses `φ`), `μ(x, y) = (x, y) : Sᵖ ∧ S^q → S^{p+q}`. `Σₚ × Σ_q` acts through
`A ⊕ B`, and the left law `μ_σ` involves the non-identity permutation `1 ⊕ χ_{q,r}` when
`q, r ≥ 1`. That `μ` is the canonical map into `𝕊 ∧_S 𝕊` is not formalized (`∧_S` is not in the
library).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §11, p. 35.
Catalogue: ht-con-comparison-weak-map-ux-uy-u-x-s-y-between-the-naive-and-d-sp. -/
def symSpherePairing : Pairing symSphere symSphere symSphere where
  μ p q x y := catσ p q (p + q) rfl x y
  continuous_μ p q := continuous_catσ p q _ rfl
  μ_base p q x y := ⟨by cases y <;> rfl, by cases x <;> rfl⟩
  μ_act p q A B C hC x y := symSphere.σ_equivariant p q (p + q) rfl A B C hC x y
  σ_μ p q r x y v := spherePairing.σ_μ p q r x y v
  μ_σ p q r C hC x y v := by
    have hC' : (C : Matrix (Fin (p + r + q)) (Fin (p + r + q)) ℝ) =
        (LoopModels.permSum (show p + (q + r) = p + r + q by omega) 1
          ((finCongr (Nat.add_comm q r)).trans finAddFlip)).permMatrix ℝ := by
      rw [hC, LoopModels.one_eq_permMatrix, LoopModels.blockMatrix_permMatrix]
    rcases x with _ | x <;> rcases y with _ | y <;> rcases v with _ | v <;> try rfl
    change OnePoint.some _ = OnePoint.some _
    refine congrArg OnePoint.some ?_
    rw [hC', Matrix.permMatrix_mulVec, append_comp_permSum_chi]

/-- The transposition `1 ⊕ χ_{1,1}` of `S² = S⁰ ∧ S¹ ∧ S¹`, the element of `Σ₂` that the left law
`μ_σ` asks for at `p = 0`, `q = r = 1`. -/
def swapTwo : permGroup (0 + 1 + 1) :=
  ⟨blockMatrix (show 0 + (1 + 1) = 0 + 1 + 1 by omega) 1
      (Equiv.Perm.permMatrix ℝ ((finCongr (Nat.add_comm 1 1)).trans finAddFlip)),
    LoopModels.blockMatrix_mem_permGroup _ (Submonoid.one_mem _)
      (LoopModels.permMatrix_mem_permGroup _ _)⟩

/-- Identification: `Σₙ` acts on `Sⁿ` by permuting coordinates, and `μ` is concatenation. -/
theorem symSphere_act_permMatrix_and_μ (n : ℕ) (α : Equiv.Perm (Fin n)) (x : Fin n → ℝ)
    (p q : ℕ) (a : Fin p → ℝ) (b : Fin q → ℝ) :
    symSphere.act n ⟨α.permMatrix ℝ, LoopModels.permMatrix_mem_permGroup n α⟩
        (x : OnePoint (Fin n → ℝ)) = ((x ∘ α : Fin n → ℝ) : OnePoint (Fin n → ℝ)) ∧
      symSpherePairing.μ p q (a : OnePoint (Fin p → ℝ)) (b : OnePoint (Fin q → ℝ)) =
        ((Fin.append a b : Fin (p + q) → ℝ) : OnePoint (Fin (p + q) → ℝ)) :=
  ⟨congrArg OnePoint.some (Matrix.permMatrix_mulVec α),
    congrArg OnePoint.some (funext fun _ => rfl)⟩

/-- The permutation of spheres in the sphere pairing (that `φ` is not a map of prespectra is not
formalized): at `p = 0`, `q = r = 1`, with `v = 1`, `y = 2`, the two ways
`S⁰ ∧ S¹ ∧ S¹ → S²` differ (`(1, 2)` against `(2, 1)`), and the left law `μ_σ` relates them by
the transposition `swapTwo`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §11, p. 35. -/
theorem symSpherePairing_permutation_of_spheres :
    symSpherePairing.μ (0 + 1) 1
        (symSphere.σ 0 1 (0 + 1) rfl ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))
          ((fun _ => 1 : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ)))
        ((fun _ => 2 : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ)) ≠
      symSphere.σ (0 + 1) 1 (0 + 1 + 1) rfl
        (symSpherePairing.μ 0 1 ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))
          ((fun _ => 2 : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ)))
        ((fun _ => 1 : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ)) ∧
    symSpherePairing.μ (0 + 1) 1
        (symSphere.σ 0 1 (0 + 1) rfl ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))
          ((fun _ => 1 : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ)))
        ((fun _ => 2 : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ)) =
      symSphere.act (0 + 1 + 1) swapTwo (symSphere.σ (0 + 1) 1 (0 + 1 + 1) rfl
        (symSpherePairing.μ 0 1 ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))
          ((fun _ => 2 : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ)))
        ((fun _ => 1 : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ))) := by
  refine ⟨fun h => ?_, symSpherePairing.μ_σ 0 1 1 swapTwo rfl _ _ _⟩
  have h0 := congrFun (Option.some_injective _ h) 0
  norm_num [catσ, LoopModels.append_apply] at h0

/-- Separation (of `symSphere`; the pairing is not named): at `p = 0`, `q = r = 1` the left law
`μ_σ` of `symSpherePairing` binds with a group element that moves a point of `S²`. -/
theorem symSpherePairing_μ_σ_binds : ∃ C : permGroup (0 + 1 + 1),
    (C : Matrix (Fin (0 + 1 + 1)) (Fin (0 + 1 + 1)) ℝ) =
      blockMatrix (show 0 + (1 + 1) = 0 + 1 + 1 by omega) 1
        (Equiv.Perm.permMatrix ℝ ((finCongr (Nat.add_comm 1 1)).trans finAddFlip)) ∧
    ∃ z, symSphere.act (0 + 1 + 1) C z ≠ z :=
  ⟨swapTwo, rfl, _, fun h => symSpherePairing_permutation_of_spheres.1
    (symSpherePairing_permutation_of_spheres.2.trans h)⟩

/-- The same separation fails at the degenerate `spherePairing` (`D = N`): every group element
the left law admits there acts as the identity on `S²`. -/
theorem spherePairing_μ_σ_idle : ¬ ∃ C : natGroup (0 + 1 + 1),
    (C : Matrix (Fin (0 + 1 + 1)) (Fin (0 + 1 + 1)) ℝ) =
      blockMatrix (show 0 + (1 + 1) = 0 + 1 + 1 by omega) 1
        (Equiv.Perm.permMatrix ℝ ((finCongr (Nat.add_comm 1 1)).trans finAddFlip)) ∧
    ∃ z, sphere.act (0 + 1 + 1) C z ≠ z :=
  fun ⟨_, _, _, h⟩ => h rfl

end MatrixGroupSpectrum.SymSpherePairingModel

namespace MatrixGroupSpectrum.StableEquivalenceSanity

/-- The free prespectrum `F_n Sᵏ` (`D = N`) with its universal property: level `q ≥ n` is
`Sᵏ ∧ S^{q-n}` and level `q < n` a point; the unit `Sᵏ → (F_n Sᵏ)ₙ` is `a ↦ (a, 0)`, and a based
map `g : Sᵏ → Yₙ` extends uniquely by `(a, v) ↦ σ(g a, v)`. Universe `0` only.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 8.4
(printed p. 25, pdf p. 25), and proof of Lemma 8.6, where the free spectra on spheres and their
universal property are introduced.
Catalogue: ht-con-the-map-n-f-n-1-s-1-f-n-s-0. -/
def freeOnSphere (n k : ℕ) : FreeOnSphere.{0} natGroup n k where
  obj := LoopModels.freeSphereObj n k
  unit := LoopModels.fUnitMap n k
  unit_infty := rfl
  lift g hg := LoopModels.fextHom _ g.continuous hg
  lift_unit g hg v := LoopModels.fextHom_unit _ g hg v
  lift_unique g hg φ hφ := LoopModels.fextHom_unique g hg φ hφ

/-- The free prespectrum `F_1 S¹` (`D = N`), the source of `λ_0 : F_1S¹ → F_0S⁰`:
level `q ≥ 1` is `S¹ ∧ S^{q-1}`, level `0` a point, the unit `S¹ → (F_1S¹)₁` is `a ↦ (a, 0)`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 8.4
(printed p. 25, pdf p. 25), where the free spectra `F_n` are defined.
Catalogue: ht-con-the-map-n-f-n-1-s-1-f-n-s-0. -/
def freeOnSphereOneOne : FreeOnSphere.{0} natGroup 1 1 :=
  freeOnSphere 1 1

/-- Identification: the unit of `F_1S¹` sends a finite point `a ∈ ℝ` of `S¹` to `(a, 0)` in
`(F_1S¹)₁ = S¹ ∧ S⁰`.
Catalogue: ht-con-the-map-n-f-n-1-s-1-f-n-s-0. -/
theorem freeOnSphereOneOne_unit_coe (a : Fin 1 → ℝ) :
    freeOnSphereOneOne.unit (a : OnePoint (Fin 1 → ℝ)) =
      (Option.some ⟨(a, 0), le_rfl⟩ : LoopModels.FLev 1 1 1) :=
  LoopModels.fproj_some (n := 1) (k := 1) (q := 1) le_rfl a 0

/-- Identification: level `0` of `F_1S¹` is a point.
Catalogue: ht-con-the-map-n-f-n-1-s-1-f-n-s-0. -/
theorem freeOnSphereOneOne_level_zero (x y : freeOnSphereOneOne.obj.X 0) : x = y :=
  (LoopModels.flev_eq_none (by omega) x).trans (LoopModels.flev_eq_none (by omega) y).symm

/-- Separation from `freeOnSphere 0 0` (`F_0S⁰`; `FreeSphereSanity.seqSphereFree` is another model, not compared here): level `0` of `F_0S⁰` is
`S⁰`, whose finite point is not the basepoint, while level `0` of `F_1S¹` is a point.
Catalogue: ht-con-the-map-n-f-n-1-s-1-f-n-s-0. -/
theorem freeOnSphere_zero_zero_unit_ne_base :
    (freeOnSphere 0 0).unit ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)) ≠
      (freeOnSphere 0 0).obj.base 0 := by
  change LoopModels.fproj 0 0 0 (Sum.inl (OnePoint.some 0, OnePoint.some 0)) ≠ none
  rw [LoopModels.fproj_some le_rfl]
  exact Option.some_ne_none _

/-- Instance of `lambda_unit` (which holds for any pair of free spectra; used below):
`λ_0 : F_1S¹ → F_0S⁰` sends the unit `v ∈ S¹` to `σ(η(1), v)` in `(F_0S⁰)₁`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 8.4
(printed p. 25, pdf p. 25), where the map `λ_n : F_{n+1}S¹ → F_nS⁰` is introduced.
Catalogue: ht-con-the-map-n-f-n-1-s-1-f-n-s-0. -/
theorem lambda_zero_unit (v : OnePoint (Fin 1 → ℝ)) :
    (lambda freeOnSphereOneOne (freeOnSphere 0 0)).f 1 (freeOnSphereOneOne.unit v) =
      (freeOnSphere 0 0).obj.σ 0 1 1 rfl
        ((freeOnSphere 0 0).unit ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))) v :=
  lambda_unit _ _ v

/-- Separation: `λ_0` is not the zero map; a finite point of `S¹ ⊆ (F_1S¹)₁` does not go to the
basepoint of `(F_0S⁰)₁ = S¹`.
Catalogue: ht-con-the-map-n-f-n-1-s-1-f-n-s-0. -/
theorem lambda_zero_unit_ne_base (a : Fin 1 → ℝ) :
    (lambda freeOnSphereOneOne (freeOnSphere 0 0)).f 1
        (freeOnSphereOneOne.unit (a : OnePoint (Fin 1 → ℝ))) ≠
      (freeOnSphere 0 0).obj.base 1 := by
  rw [lambda_zero_unit]
  change LoopModels.flevσ 0 1 1 rfl
    (LoopModels.fproj 0 0 0 (Sum.inl (OnePoint.some 0, OnePoint.some 0)))
    (OnePoint.some a) ≠ none
  rw [LoopModels.fproj_some le_rfl]
  exact Option.some_ne_none _

/-- `λ_0` at a level `q = m + 1 ≥ 1`: `(a, v) ∈ S¹ ∧ S^m` goes to `(a, v) ∈ S⁰ ∧ S^{m+1}`. -/
theorem lambda_zero_some (m : ℕ) (a : Fin 1 → ℝ) (v : Fin (m + 1 - 1) → ℝ) (h : 1 ≤ m + 1) :
    (lambda freeOnSphereOneOne (freeOnSphere 0 0)).f (m + 1)
        (Option.some ⟨(a, v), h⟩ : LoopModels.FLev 1 1 (m + 1)) =
      (Option.some ⟨(0, Fin.append a v ∘ Fin.cast (by omega)), Nat.zero_le _⟩ :
        LoopModels.FLev 0 0 (m + 1)) := by
  change LoopModels.flevσ 1 (m + 1 - 1) (m + 1) (by omega) (LoopModels.flevσ 0 1 1 rfl
    (LoopModels.fproj 0 0 0 (Sum.inl (OnePoint.some 0, OnePoint.some 0))) (OnePoint.some a))
      (OnePoint.some v) = _
  rw [LoopModels.fproj_some le_rfl]
  refine congrArg Option.some (Subtype.ext (Prod.ext (Subsingleton.elim _ _) (funext fun i => ?_)))
  simp only [Function.comp_apply, LoopModels.append_apply, Fin.val_cast]
  split_ifs <;> first
    | omega
    | exact congrArg a (Fin.ext (by simp only; omega))
    | exact congrArg v (Fin.ext (by simp only))

/-- From the proof of Lemma 8.6 (bijectivity only; the π_*-isomorphism is not formalized) at
`n = 0`, `D = N`: `λ_0 : F_1S¹ → F_0S⁰` is bijective at every level `q ≥ 1` (at level `0` it is
the inclusion of a point in `S⁰`, see `freeOnSphereOneOne_level_zero` and
`freeOnSphere_zero_zero_unit_ne_base`).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, proof of Lemma 8.6
(printed p. 25, pdf p. 25), which compares `λ_n` levelwise.
Catalogue: ht-con-the-map-n-f-n-1-s-1-f-n-s-0. -/
theorem lambda_zero_bijective (m : ℕ) :
    Function.Bijective ((lambda freeOnSphereOneOne (freeOnSphere 0 0)).f (m + 1)) := by
  have e : m + 1 - 0 = 1 + (m + 1 - 1) := by omega
  refine ⟨fun x y hxy => ?_, fun y => ?_⟩
  · rcases x with _ | ⟨⟨a, v⟩, hx⟩ <;> rcases y with _ | ⟨⟨a', v'⟩, hy⟩
    · rfl
    · rw [lambda_zero_some] at hxy
      exact absurd hxy.symm (Option.some_ne_none _)
    · rw [lambda_zero_some] at hxy
      exact absurd hxy (Option.some_ne_none _)
    · rw [lambda_zero_some, lambda_zero_some] at hxy
      have H := congrArg (fun z => z.1.2) (Option.some_injective _ hxy)
      simp only at H
      have ha : a = a' := funext fun i => by
        have := congrFun H (Fin.cast e.symm (Fin.castAdd _ i))
        simpa only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self, Fin.append_left]
          using this
      have hv : v = v' := funext fun j => by
        have := congrFun H (Fin.cast e.symm (Fin.natAdd 1 j))
        simpa only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self, Fin.append_right]
          using this
      subst ha hv
      rfl
  · rcases y with _ | ⟨⟨c, w⟩, hy⟩
    · exact ⟨none, rfl⟩
    · refine ⟨Option.some ⟨(fun i => w (Fin.cast e.symm (Fin.castAdd _ i)),
        fun j => w (Fin.cast e.symm (Fin.natAdd 1 j))), by omega⟩, ?_⟩
      rw [lambda_zero_some]
      refine congrArg Option.some (Subtype.ext (Prod.ext (Subsingleton.elim _ _)
        (funext fun i => ?_)))
      simp only [Function.comp_apply, LoopModels.append_apply, Fin.val_cast]
      split_ifs
      · exact congrArg w (Fin.ext (by simp only [Fin.val_cast, Fin.val_castAdd]))
      · exact congrArg w (Fin.ext (by simp only [Fin.val_cast, Fin.val_natAdd]; omega))

/-- A model of the source's `R` on symmetric spectra (`D = Σ`). Function spectra are not in the
library and no isomorphism with `F_S(F_1S¹, X)` is formalized; the source gives only the levels,
and the action and structure maps are a choice made here. Levels `(RX)ₘ = ΩXₘ₊₁`
with `Σₘ` acting through `A ↦ A ⊕ 1`, structure maps `(ω, v) ↦ (s ↦ τ · σ(ω s, v))` (`τ` the
shuffle moving the loop coordinate past `v`), and `λ^* = σ̃ : X → RX`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, proof of Proposition 8.8
(printed p. 26, pdf p. 26), where the functor `R` and the map `λ^*` are introduced.
Catalogue: ht-con-the-functor-r-and-its-iterates-r-n. -/
def shiftedLoop : ShiftedLoopFunctor.{u} permGroup where
  obj := LoopModels.rFunctor
  levelHomeo _ _ := Homeomorph.refl _
  levelHomeo_natural _ _ _ := rfl
  lambdaStar := LoopModels.lambdaStar
  levelHomeo_lambdaStar _ _ _ := rfl
  levelHomeo_act X m A C hC ω s := by
    change X.act (m + 1) (LoopModels.sumOne A) (ω.1 s) = X.act (m + 1) C (ω.1 s)
    rw [show C = LoopModels.sumOne A from Subtype.ext hC]

/-- Identification: `λ^* : X → RX` sends `x ∈ Xₘ` to the loop `s ↦ σ(x, s)`.
Catalogue: ht-con-the-functor-r-and-its-iterates-r-n. -/
theorem shiftedLoop_lambdaStar_apply (X : MatrixGroupSpectrum.{u} ℝ permGroup) (m : ℕ)
    (x : X.X m) (s : OnePoint (Fin 1 → ℝ)) :
    ((shiftedLoop.lambdaStar.app X).f m x).1 s = X.σ m 1 (m + 1) rfl x s :=
  rfl

/-- Identification: the structure maps of `RX` are `(ω, v) ↦ (s ↦ τ · σ(ω s, v))`.
Catalogue: ht-con-the-functor-r-and-its-iterates-r-n. -/
theorem shiftedLoop_σ_apply (X : MatrixGroupSpectrum.{u} ℝ permGroup) (m p l : ℕ)
    (h : m + p = l) (ω : (shiftedLoop.obj.obj X).X m) (v : OnePoint (Fin p → ℝ))
    (s : OnePoint (Fin 1 → ℝ)) :
    ((shiftedLoop.obj.obj X).σ m p l h ω v).1 s = X.act (l + 1)
      (LoopModels.twist m l (by omega)) (X.σ (m + 1) p (l + 1) (by omega) (ω.1 s) v) :=
  rfl

/-- Instance of `lambdaStar_level_of_omega` (true of any `R`); the source's assertion:
for an Ω-spectrum `E`, `λ^* : E → RE` is a level equivalence.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, proof of Proposition 8.8
(printed p. 26, pdf p. 26).
Catalogue: ht-con-the-functor-r-and-its-iterates-r-n. -/
theorem shiftedLoop_lambdaStar_level {E : MatrixGroupSpectrum.{u} ℝ permGroup}
    (hE : ∀ n m, (E.adjointStructureMap n m).IsWeakHomotopyEquiv) :
    levelWeakHomotopyEquivalences (shiftedLoop.lambdaStar.app E) :=
  lambdaStar_level_of_omega shiftedLoop hE

/-- Failing competitor for the Ω-hypothesis (true of any `R`, by `levelHomeo_lambdaStar`; `R` of
this spectrum is a point at every level): on `S⁰` concentrated in degree `0` `λ^*` is not a level
equivalence; at level `0` it sends both points of `S⁰` to the one loop in a point. So the
Ω-hypothesis above is needed (true of every `ShiftedLoopFunctor permGroup`).
Catalogue: ht-con-the-functor-r-and-its-iterates-r-n. -/
theorem shiftedLoop_lambdaStar_not_level_pointZero :
    ¬ levelWeakHomotopyEquivalences (shiftedLoop.lambdaStar.app LoopModels.pointZero) := by
  intro h
  have hs : ∀ a b : LoopModels.pointZero.X 1, a = b := fun a b =>
    Subtype.ext ((a.2.resolve_left one_ne_zero).trans (b.2.resolve_left one_ne_zero).symm)
  have e := (h 0).1.1
    (a₁ := ZerothHomotopy.mk (⟨true, Or.inl rfl⟩ : LoopModels.pointZero.X 0))
    (a₂ := ZerothHomotopy.mk (LoopModels.pointZero.base 0))
    (congrArg ZerothHomotopy.mk (Subtype.ext (ContinuousMap.ext fun _ => hs _ _)))
  obtain ⟨γ⟩ := Quotient.exact e
  have := @PreconnectedSpace.constant unitInterval _ (LoopModels.pointZero.X 0) _
    (LoopModels.discreteTopology_pointZero 0) inferInstance γ.toFun γ.continuous_toFun 0 1
  exact LoopModels.pointZero_true_ne_base (γ.source.symm.trans (this.trans γ.target))

/-- `S⁰` concentrated in degree `0` is not an Ω-spectrum (by `shiftedLoop_lambdaStar_level`): not all of its adjoint structure maps are weak homotopy
equivalences.
Catalogue: ht-con-the-functor-r-and-its-iterates-r-n. -/
theorem pointZero_not_omega :
    ¬ ∀ n m, (LoopModels.pointZero.adjointStructureMap n m).IsWeakHomotopyEquiv :=
  fun h => shiftedLoop_lambdaStar_not_level_pointZero (shiftedLoop_lambdaStar_level h)

/-- The shuffle `τ` in the structure maps of `R` acts, seen at the symmetric sphere: for the loop
`ω = id : S¹ → S¹` in `(R𝕊)₀`, `σ_{R𝕊}(ω, v)(s) = τ · σ(ω s, v)` is `(2, 1)` at `s = 1`, `v = 2`,
not the unshuffled `σ(ω s, v) = (1, 2)`; so `τ ≠ 1` in `Σ₂`.
Catalogue: ht-con-the-functor-r-and-its-iterates-r-n. -/
theorem shiftedLoop_σ_symSphere_ne :
    ((shiftedLoop.obj.obj SymSpherePairingModel.symSphere).σ 0 1 1 rfl
        (⟨ContinuousMap.id _, rfl⟩ : (shiftedLoop.obj.obj SymSpherePairingModel.symSphere).X 0)
        ((fun _ => 2 : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ))).1
        ((fun _ => 1 : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ)) ≠
      SymSpherePairingModel.symSphere.σ (0 + 1) 1 (1 + 1) rfl
        ((fun _ => 1 : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ))
        ((fun _ => 2 : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ)) ∧
    LoopModels.twist 0 1 (by omega) ≠ 1 := by
  have key : ((shiftedLoop.obj.obj SymSpherePairingModel.symSphere).σ 0 1 1 rfl
        (⟨ContinuousMap.id _, rfl⟩ : (shiftedLoop.obj.obj SymSpherePairingModel.symSphere).X 0)
        ((fun _ => 2 : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ))).1
        ((fun _ => 1 : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ)) ≠
      SymSpherePairingModel.symSphere.σ (0 + 1) 1 (1 + 1) rfl
        ((fun _ => 1 : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ))
        ((fun _ => 2 : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ)) := by
    intro h
    change OnePoint.map ((LoopModels.tau 0 1 (by omega)).permMatrix ℝ).mulVec
      (OnePoint.some _) = OnePoint.some _ at h
    rw [OnePoint.map_some, Matrix.permMatrix_mulVec] at h
    have h0 := congrFun (Option.some_injective _ h) 0
    norm_num [LoopModels.tau, LoopModels.mkPerm, LoopModels.tf, LoopModels.append_apply] at h0
  refine ⟨key, fun h1 => key ?_⟩
  change SymSpherePairingModel.symSphere.act (1 + 1) (LoopModels.twist 0 1 (by omega))
    (SymSpherePairingModel.symSphere.σ (0 + 1) 1 (1 + 1) rfl
      ((fun _ => 1 : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ))
      ((fun _ => 2 : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ))) = _
  rw [h1, SymSpherePairingModel.symSphere.act_one]

/-- Maps of reduced telescopes built from continuous stages are continuous. -/
theorem continuous_telescopeMap {A B : ℕ → Type u} [∀ n, TopologicalSpace (A n)]
    [∀ n, TopologicalSpace (B n)] {a : ∀ n, A n} {b : ∀ n, B n} {f : ∀ n, C(A n, A (n + 1))}
    {f' : ∀ n, C(B n, B (n + 1))} (g : ∀ n, A n → B n) (hg : ∀ n, g n (a n) = b n)
    (hgf : ∀ n x, g (n + 1) (f n x) = f' n (g n x)) (hc : ∀ n, Continuous (g n)) :
    Continuous (ContinuousMap.ReducedMappingTelescope.map g hg hgf) :=
  continuous_quot_lift _ (continuous_quot_mk.comp (continuous_sigma fun j =>
    continuous_sigmaMk.comp ((hc j).prodMap continuous_id)))

section QSpec

variable (R : ShiftedLoopFunctor.{u} permGroup) (X : MatrixGroupSpectrum.{u} ℝ permGroup)

/-- The level `(QX)ₘ`, the reduced telescope of the `(RʲX)ₘ`. -/
abbrev Tel (m : ℕ) : Type u :=
  ContinuousMap.ReducedMappingTelescope (fun j => ((R.iter j).obj X).base m)
    fun j => ⟨((R.iterLambda j).app X).f m, ((R.iterLambda j).app X).continuous_f m⟩

/-- The stagewise action on the telescope. -/
def telAct (m : ℕ) (A : permGroup m) : Tel R X m → Tel R X m :=
  ContinuousMap.ReducedMappingTelescope.map (fun j => ((R.iter j).obj X).act m A)
    (fun j => ((R.iter j).obj X).act_base m A)
    (fun j x => by exact (((R.iterLambda j).app X).f_act m A x).symm)

/-- The stagewise structure maps of the telescope. -/
def telσ (m p k : ℕ) (h : m + p = k) (w : Tel R X m) (v : OnePoint (Fin p → ℝ)) : Tel R X k :=
  ContinuousMap.ReducedMappingTelescope.map (fun j y => ((R.iter j).obj X).σ m p k h y v)
    (fun j => ((R.iter j).obj X).σ_base m p k h v)
    (fun j x => by exact (((R.iterLambda j).app X).f_σ m p k h x v).symm) w

/-- The stagewise structure maps of the telescope are continuous. -/
theorem continuous_telσ (m p k : ℕ) (h : m + p = k) :
    Continuous fun q : Tel R X m × OnePoint (Fin p → ℝ) => telσ R X m p k h q.1 q.2 := by
  refine isQuotientMap_quot_mk.continuous_lift_prod_left ?_
  have hc : Continuous fun q : Σ j, (((R.iter j).obj X).X m × unitInterval) ×
      OnePoint (Fin p → ℝ) =>
      (Quot.mk _ ⟨q.1, (((R.iter q.1).obj X).σ m p k h q.2.1.1 q.2.2, q.2.1.2)⟩ : Tel R X k) :=
    continuous_sigma fun j => continuous_quot_mk.comp (continuous_sigmaMk.comp
      ((((R.iter j).obj X).continuous_σ m p k h |>.comp ((continuous_fst.comp
        continuous_fst).prodMk continuous_snd)).prodMk (continuous_snd.comp continuous_fst)))
  exact hc.comp (Homeomorph.sigmaProdDistrib).continuous

/-- The symmetric spectrum `QX`, levelwise the reduced telescope of the `(RʲX)ₘ`. -/
def qSpec : MatrixGroupSpectrum.{u} ℝ permGroup where
  X := Tel R X
  base m := Quot.mk _ ⟨0, (((R.iter 0).obj X).base m, 0)⟩
  act := telAct R X
  σ := telσ R X
  act_one m w := by
    obtain ⟨⟨j, y, t⟩⟩ := w
    exact congrArg (fun z => (Quot.mk _ ⟨j, (z, t)⟩ : Tel R X m)) (((R.iter j).obj X).act_one m y)
  act_mul m A B w := by
    obtain ⟨⟨j, y, t⟩⟩ := w
    exact congrArg (fun z => (Quot.mk _ ⟨j, (z, t)⟩ : Tel R X m))
      (((R.iter j).obj X).act_mul m A B y)
  act_base m A := congrArg (fun z => (Quot.mk _ ⟨0, (z, 0)⟩ : Tel R X m))
    (((R.iter 0).obj X).act_base m A)
  continuous_act m := continuous_prod_of_discrete_left.2 fun A => by
    change Continuous (telAct R X m A)
    exact continuous_telescopeMap (fun j => ((R.iter j).obj X).act m A) _ _ fun j =>
      (((R.iter j).obj X).continuous_act m).comp (continuous_const.prodMk continuous_id)
  continuous_σ m p k h := continuous_telσ R X m p k h
  σ_base m p k h v :=
    congrArg (fun z => (Quot.mk _ ⟨0, (z, 0)⟩ : Tel R X k)) (((R.iter 0).obj X).σ_base m p k h v)
  σ_infty m p k h w := by
    obtain ⟨⟨j, y, t⟩⟩ := w
    exact (congrArg (fun z => (Quot.mk _ ⟨j, (z, t)⟩ : Tel R X k))
      (((R.iter j).obj X).σ_infty m p k h y)).trans
      (Quot.sound (Or.inr ⟨rfl, rfl⟩))
  σ_zero m w := by
    obtain ⟨⟨j, y, t⟩⟩ := w
    exact congrArg (fun z => (Quot.mk _ ⟨j, (z, t)⟩ : Tel R X m)) (((R.iter j).obj X).σ_zero m y)
  σ_assoc n m p k l h₁ h₂ w a b := by
    obtain ⟨⟨j, y, t⟩⟩ := w
    exact congrArg (fun z => (Quot.mk _ ⟨j, (z, t)⟩ : Tel R X l))
      (((R.iter j).obj X).σ_assoc n m p k l h₁ h₂ y a b)
  σ_equivariant n m k h A B C hC w v := by
    obtain ⟨⟨j, y, t⟩⟩ := w
    exact congrArg (fun z => (Quot.mk _ ⟨j, (z, t)⟩ : Tel R X k))
      (((R.iter j).obj X).σ_equivariant n m k h A B C hC y v)

/-- `ι : X → QX`, the inclusion of the start of the telescope. -/
def qι : X ⟶ qSpec R X where
  f _ x := Quot.mk _ ⟨0, (x, 0)⟩
  continuous_f _ := continuous_quot_mk.comp (continuous_sigmaMk.comp
    (continuous_id.prodMk continuous_const))
  f_base _ := rfl
  f_act _ _ _ := rfl
  f_σ _ _ _ _ _ _ := rfl

end QSpec

/-- `Q` on maps, stagewise `Rʲf`. -/
def qMap (R : ShiftedLoopFunctor.{u} permGroup) {X Y : MatrixGroupSpectrum.{u} ℝ permGroup}
    (f : X ⟶ Y) : qSpec R X ⟶ qSpec R Y where
  f m := ContinuousMap.ReducedMappingTelescope.map
      (fun j => ((R.iter j).map f).f m) (fun j => ((R.iter j).map f).f_base m)
      (fun j x => by exact (congrArg (fun φ : (R.iter j).obj X ⟶ (R.iter (j + 1)).obj Y =>
        φ.f m x) ((R.iterLambda j).naturality f)).symm)
  continuous_f m := continuous_telescopeMap _ _ _ fun j => ((R.iter j).map f).continuous_f m
  f_base m := congrArg (fun z => (Quot.mk _ ⟨0, (z, 0)⟩ : Tel R Y m))
    (((R.iter 0).map f).f_base m)
  f_act m A w := by
    obtain ⟨⟨j, y, t⟩⟩ := w
    exact congrArg (fun z => (Quot.mk _ ⟨j, (z, t)⟩ : Tel R Y m)) (((R.iter j).map f).f_act m A y)
  f_σ m p k h w v := by
    obtain ⟨⟨j, y, t⟩⟩ := w
    exact congrArg (fun z => (Quot.mk _ ⟨j, (z, t)⟩ : Tel R Y k))
      (((R.iter j).map f).f_σ m p k h y v)

/-- The functor `Q`, levelwise the telescope of the `Rʲ`. -/
def qFunctor (R : ShiftedLoopFunctor.{u} permGroup) :
    MatrixGroupSpectrum.{u} ℝ permGroup ⥤ MatrixGroupSpectrum.{u} ℝ permGroup where
  obj := qSpec R
  map := qMap R
  map_id X := LoopModels.hom_ext fun m => funext fun w => by
    obtain ⟨⟨j, y, t⟩⟩ := w
    refine congrArg (fun z => (Quot.mk _ ⟨j, (z, t)⟩ : Tel R X m)) ?_
    change ((R.iter j).map (𝟙 X)).f m y = y
    rw [CategoryTheory.Functor.map_id]
    rfl
  map_comp {_ _ Z} f g := LoopModels.hom_ext fun m => funext fun w => by
    obtain ⟨⟨j, y, t⟩⟩ := w
    refine congrArg (fun z => (Quot.mk _ ⟨j, (z, t)⟩ : Tel R Z m)) ?_
    change ((R.iter j).map (f ≫ g)).f m y = ((R.iter j).map g).f m (((R.iter j).map f).f m y)
    rw [CategoryTheory.Functor.map_comp]
    rfl

/-- The natural transformation `ι : 𝟭 → Q`. -/
def qιNat (R : ShiftedLoopFunctor.{u} permGroup) : 𝟭 _ ⟶ qFunctor R where
  app := qι R
  naturality _ _ _ := LoopModels.hom_ext fun _ => funext fun _ => rfl

/-- The stable replacement `Q = hocolim Rⁿ` of the functor `R` of `shiftedLoop` on
symmetric spectra (`D = Σ`): `(QX)ₘ` is the reduced telescope of `Xₘ → (RX)ₘ → (R²X)ₘ → ⋯` along
`(Rʲλ^*)ₘ`, with stagewise structure maps and `Σₘ`-actions, and `ι : X → QX` the inclusion at the
start.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, proof of Proposition 8.8
(printed p. 26, pdf p. 26), where `Q` is defined as the telescope of the iterates `Rⁿ`.
Catalogue: ht-con-the-functor-q-stable-replacement-telescope-of-the-r-n. -/
def stableReplacement : StableReplacement shiftedLoop.{u} where
  obj := qFunctor shiftedLoop
  ι := qιNat shiftedLoop
  levelHomeo _ _ := Homeomorph.refl _
  levelHomeo_ι _ _ _ := rfl
  levelHomeo_natural _ _ _ := rfl
  levelHomeo_σ _ _ _ _ _ := rfl
  levelHomeo_act _ _ _ _ := rfl

/-- Field `levelHomeo_ι` restated (`rfl`): `ι : X → QX` puts `x ∈ Xₘ` at the start `[0, x, 0]` of
the telescope.
Catalogue: ht-con-the-functor-q-stable-replacement-telescope-of-the-r-n. -/
theorem stableReplacement_ι_apply (X : MatrixGroupSpectrum.{u} ℝ permGroup) (m : ℕ)
    (x : X.X m) : (stableReplacement.ι.app X).f m x = Quot.mk _ ⟨0, (x, 0)⟩ :=
  rfl

/-- The gluing relation of the telescope at stage `0` (`Quot.sound`; true of any reduced
telescope): `[0, x, 1] = [1, σ̃ x, 0]` in `(QX)ₘ`.
Catalogue: ht-con-the-functor-q-stable-replacement-telescope-of-the-r-n. -/
theorem stableReplacement_glue (X : MatrixGroupSpectrum.{u} ℝ permGroup) (m : ℕ) (x : X.X m) :
    (Quot.mk _ ⟨0, (x, 1)⟩ : (stableReplacement.obj.obj X).X m) =
      Quot.mk _ ⟨1, ((shiftedLoop.lambdaStar.app X).f m x, 0)⟩ :=
  Quot.sound (Or.inl ⟨0, x, rfl, rfl⟩)

/-- Instance of `StableReplacement.ι_injective` (true of any `Q`; not a statement of the source):
`ι : X → QX` is injective at every level.
Catalogue: ht-con-the-functor-q-stable-replacement-telescope-of-the-r-n. -/
theorem stableReplacement_ι_injective (X : MatrixGroupSpectrum.{u} ℝ permGroup) (m : ℕ) :
    Function.Injective ((stableReplacement.ι.app X).f m) :=
  StableReplacement.ι_injective stableReplacement X m

/-- Corollary of `ι_injective` (true of any `Q`): `Q` does not collapse `S⁰` concentrated in
degree `0` (where `λ^*` is not a level equivalence): the finite point of `S⁰` goes to a point of
`(QX)₀` other than the basepoint.
Catalogue: ht-con-the-functor-q-stable-replacement-telescope-of-the-r-n. -/
theorem stableReplacement_ι_pointZero_ne_base :
    (stableReplacement.ι.app LoopModels.pointZero).f 0 ⟨true, Or.inl rfl⟩ ≠
      (stableReplacement.obj.obj LoopModels.pointZero).base 0 := fun e =>
  LoopModels.pointZero_true_ne_base (stableReplacement_ι_injective _ 0
    (e.trans ((stableReplacement.ι.app LoopModels.pointZero).f_base 0).symm))

/-- `ι : X → QX` is not a level equivalence at `S⁰` concentrated in degree `0`: in `(QX)₀` the
point `ι(true) = [0, true, 0]` is joined to the basepoint by `t ↦ [0, true, t]`, then the gluing
`[0, true, 1] = [1, σ̃ true, 0]`, and `σ̃ true` is the basepoint of a point. So `ι` is not injective
on `π₀` at level `0` (not the source's; agrees with the case `q = m = 0` of
`π_q((QX)(m)) ≅ π_{q-m}(X)`, with `π₀(X₀) = S⁰`).
Catalogue: ht-con-the-functor-q-stable-replacement-telescope-of-the-r-n. -/
theorem stableReplacement_ι_not_level_pointZero :
    ¬ levelWeakHomotopyEquivalences (stableReplacement.ι.app LoopModels.pointZero) := by
  intro h
  have hs : ∀ a b : LoopModels.pointZero.X 1, a = b := fun a b =>
    Subtype.ext ((a.2.resolve_left one_ne_zero).trans (b.2.resolve_left one_ne_zero).symm)
  have hend : (Quot.mk _ ⟨0, (⟨true, Or.inl rfl⟩, 1)⟩ :
      (stableReplacement.obj.obj LoopModels.pointZero).X 0) =
      (stableReplacement.ι.app LoopModels.pointZero).f 0 (LoopModels.pointZero.base 0) := by
    refine (stableReplacement_glue LoopModels.pointZero 0 ⟨true, Or.inl rfl⟩).trans ?_
    have hb := reducedMappingTelescope_base
      (fun j => ((shiftedLoop.{0}.iter j).obj LoopModels.pointZero).base 0)
      (fun j => ⟨((shiftedLoop.iterLambda j).app LoopModels.pointZero).f 0,
        ((shiftedLoop.iterLambda j).app LoopModels.pointZero).continuous_f 0⟩) 1 0
    exact (congrArg (fun z => (Quot.mk _ ⟨1, (z, 0)⟩ :
      (stableReplacement.obj.obj LoopModels.pointZero).X 0))
      (Subtype.ext (ContinuousMap.ext fun _ => hs _ _))).trans hb
  let γ : Path ((stableReplacement.ι.app LoopModels.pointZero).f 0 ⟨true, Or.inl rfl⟩)
      ((stableReplacement.ι.app LoopModels.pointZero).f 0 (LoopModels.pointZero.base 0)) :=
    { toFun t := Quot.mk _ ⟨0, (⟨true, Or.inl rfl⟩, t)⟩
      continuous_toFun := continuous_quot_mk.comp (continuous_sigmaMk.comp
        (continuous_const.prodMk continuous_id))
      source' := rfl
      target' := hend }
  have e := (h 0).1.1
    (a₁ := ZerothHomotopy.mk (⟨true, Or.inl rfl⟩ : LoopModels.pointZero.X 0))
    (a₂ := ZerothHomotopy.mk (LoopModels.pointZero.base 0)) (Quotient.sound ⟨γ⟩)
  obtain ⟨δ⟩ := Quotient.exact e
  have := @PreconnectedSpace.constant unitInterval _ (LoopModels.pointZero.X 0) _
    (LoopModels.discreteTopology_pointZero 0) inferInstance δ.toFun δ.continuous_toFun 0 1
  exact LoopModels.pointZero_true_ne_base (δ.source.symm.trans (this.trans δ.target))

end MatrixGroupSpectrum.StableEquivalenceSanity

end
end
end
