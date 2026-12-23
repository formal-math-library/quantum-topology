/-
The smash product of two suspension spectra.
-/
import Canon.Lemmas.AlgebraicTopology.MappingConeWeakHausdorff
import Canon.Lemmas.ComplementaryLemmas.OrthogonalSmash.Existence
import Canon.Lemmas.ComplementaryLemmas.OrthogonalSmash.Suspension
import Canon.Topology.Category.CompactlyGenerated.PointedClosed

/-!
# The smash product of two suspension spectra

For compactly generated weak Hausdorff spaces `A` and `B`, the suspension spectrum of their product
is a smash product of the suspension spectra of `A` and `B`, with the pairing
`(v ∧ a, w ∧ b) ↦ (v, w) ∧ (a, b)`.  The product is that of compactly generated spaces; it is the
ordinary product if this is compactly generated, for example if `A` and `B` are discrete.

## Main definitions

* `suspensionProduct`: the suspension spectrum of a product as a smash product.
* `discreteProduct`: the case of discrete spaces.
-/

open CategoryTheory KTop MatrixGroupSpectrum OnePoint OrthogonalSpectrum Topology

noncomputable section

namespace ComplementaryLemmas.OrthogonalSmash

/-- The levels `Sⁿ ∧ A₊` are compactly generated and weak Hausdorff if `A` is. -/
theorem hasConvenientLevels_suspension (A : Type) [TopologicalSpace A] [IsGeneratedBy KTest.{0} A]
    [WeakHausdorffSpace.{0} A] : HasConvenientLevels (suspension A) :=
  fun n => ⟨compactlyGeneratedSpace_suspension A n, weakHausdorffSpace_suspension A n⟩

/-- The two descriptions of the concatenation of spheres agree. -/
theorem sphereSmash_eq_sphereJoin {n m k : ℕ} (h : n + m = k) (v : OnePoint (Fin n → ℝ))
    (w : OnePoint (Fin m → ℝ)) : sphereSmash n m k h v w = sphereJoin h v w := by
  induction v using OnePoint.rec with
  | infty => exact (sphere ℝ).σ_base n m k h w
  | coe v => induction w using OnePoint.rec with
    | infty => rfl
    | coe w => exact sphereSmash_coe h v w

/-- `(v, u, w)` is the image of `(v, w, u)` under the matrix that exchanges the last two blocks. -/
theorem sphereSmash_exchange {n m p q k l : ℕ} (h₁ : n + p = q) (h₂ : q + m = l) (h₃ : n + m = k)
    (h₄ : k + p = l) (C : Matrix.orthogonalGroup (Fin l) ℝ)
    (hC : ∀ (a : Fin n → ℝ) (b : Fin m → ℝ) (c : Fin p → ℝ), (C : Matrix (Fin l) (Fin l) ℝ).mulVec
      (Fin.append (Fin.append a b ∘ Fin.cast h₃.symm) c ∘ Fin.cast h₄.symm) =
        Fin.append (Fin.append a c ∘ Fin.cast h₁.symm) b ∘ Fin.cast h₂.symm)
    (v : OnePoint (Fin n → ℝ)) (w : OnePoint (Fin m → ℝ)) (u : OnePoint (Fin p → ℝ)) :
    sphereSmash q m l h₂ (sphereSmash n p q h₁ v u) w =
      (sphere ℝ).act l C (sphereSmash k p l h₄ (sphereSmash n m k h₃ v w) u) := by
  simp only [sphereSmash_eq_sphereJoin]
  induction v using OnePoint.rec with
  | infty => rfl
  | coe v => induction u using OnePoint.rec with
    | infty => induction w using OnePoint.rec <;> rfl
    | coe u => induction w using OnePoint.rec with
      | infty => rfl
      | coe w => exact congrArg OnePoint.some (hC v w u).symm

variable {A B C : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
  {Z : OrthogonalSpectrum.{0}}

/-- The pairing of suspension spectra given by `f : A → B → C` is a bimorphism. -/
def suspensionBimorphism [IsGeneratedBy KTest.{0} A] [IsGeneratedBy KTest.{0} B] {f : A → B → C}
    (hf : KContinuous.{0} fun p : A × B => f p.1 p.2) :
    Bimorphism (suspension A) (suspension B) (suspension C) where
  map := suspensionPairing f
  continuous_map := kContinuous_suspensionPairing hf
  map_base n m k h x y := by
    constructor
    · induction y using Quot.ind with | mk q => ?_
      exact smash_sound (Or.inl ((sphere ℝ).σ_base n m k h q.1)) (Or.inl rfl)
    · induction x using Quot.ind with | mk q => ?_
      exact smash_sound (Or.inl ((sphere ℝ).σ_infty n m k h q.1)) (Or.inl rfl)
  map_equivariant n m k h A B C hC := Quot.ind fun p => Quot.ind fun q =>
    congrArg (Quot.mk _) (Prod.ext ((sphere ℝ).σ_equivariant n m k h A B C hC p.1 q.1) rfl)
  map_σ_right n m p q k l h₁ h₂ h₃ h₄ := Quot.ind fun x => Quot.ind fun y u => by
    subst h₁
    exact congrArg (Quot.mk _) (Prod.ext
      (FurtherTheory.sphereOrthogonalRing.μ_assoc n m p k l h₃ h₄ x.1 y.1 u).symm rfl)
  map_σ_left n m p q k l h₁ h₂ h₃ h₄ C hC := Quot.ind fun x => Quot.ind fun y u =>
    congrArg (Quot.mk _) (Prod.ext (sphereSmash_exchange h₁ h₂ h₃ h₄ C hC x.1 y.1 u) rfl)

/-- `σ(σ(z, v), w) = σ(z, (v, w))` for `z ∈ Z(0)`. -/
theorem σ_σ_zero (z : Z.X 0) {n m k : ℕ} (h : n + m = k) (v : OnePoint (Fin n → ℝ))
    (w : OnePoint (Fin m → ℝ)) : Z.σ n m k h (Z.σ 0 n n (Nat.zero_add n) z v) w =
      Z.σ 0 k k (Nat.zero_add k) z (sphereSmash n m k h v w) := by
  rw [sphereSmash_eq_sphereJoin]
  induction v using OnePoint.rec with
  | infty =>
    refine Eq.trans ?_ (Z.σ_infty 0 k k _ z).symm
    rw [Z.σ_infty, Z.σ_base]
  | coe v => induction w using OnePoint.rec with
    | infty => exact (Z.σ_infty n m k h _).trans (Z.σ_infty 0 k k _ z).symm
    | coe w =>
      subst h
      exact Z.σ_assoc 0 n m n (n + m) (Nat.zero_add n) rfl z v w

/-- `σ(z, A v) = A σ(z, v)` for `z ∈ Z(0)` and `A ∈ O(n)`. -/
theorem σ_zero_act (z : Z.X 0) {n : ℕ} (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (v : OnePoint (Fin n → ℝ)) : Z.σ 0 n n (Nat.zero_add n) z ((sphere ℝ).act n A v) =
      Z.act n A (Z.σ 0 n n (Nat.zero_add n) z v) := by
  have e : ∀ i : Fin n, (finSumFinEquiv.trans (finCongr (Nat.zero_add n))).symm i = .inr i :=
    fun i => (Equiv.symm_apply_eq _).2 (Fin.ext (by simp))
  have := Z.σ_equivariant 0 n n (Nat.zero_add n) 1 A A (by
    ext i j
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, e, e]
    rfl) z v
  rwa [Z.act_one] at this

/-- The morphism `Σ^∞ C₊ ⟶ Z` of a map `g : C → Z(0)`: `v ∧ c ↦ σ(g c, v)`. -/
def suspensionDesc (g : C(C, Z.X 0)) : suspension C ⟶ Z where
  f n := Quot.lift (fun q => Sum.elim (fun c => Z.σ 0 n n (Nat.zero_add n) (g c) q.1)
    (fun _ => Z.base n) q.2) fun q q' h => by
      have e : ∀ r : OnePoint (Fin n → ℝ) × (C ⊕ Unit), (r.1 = ∞ ∨ r.2 = .inr ()) →
          Sum.elim (fun c => Z.σ 0 n n (Nat.zero_add n) (g c) r.1) (fun _ => Z.base n) r.2 =
            Z.base n := by
        rintro ⟨v, c | c⟩ (rfl | h)
        exacts [Z.σ_infty _ _ _ _ _, (Sum.inl_ne_inr h).elim, rfl, rfl]
      exact (e q h.1).trans (e q' h.2).symm
  continuous_f n := by
    refine continuous_quot_lift _ ?_
    rw [← Homeomorph.prodSumDistrib.symm.comp_continuous_iff']
    exact continuous_sum_dom.2 ⟨(Z.continuous_σ 0 n n _).comp
      ((g.continuous.comp continuous_snd).prodMk continuous_fst), continuous_const⟩
  f_base _ := rfl
  f_act n A := Quot.ind fun ⟨v, c⟩ => by
    rcases c with c | c
    exacts [σ_zero_act (g c) A v, (Z.act_base n A).symm]
  f_σ n m k h := Quot.ind fun ⟨v, c⟩ w => by
    rcases c with c | c
    exacts [(σ_σ_zero (g c) h v w).symm, (Z.σ_base n m k h w).symm]

/-- The point `0 ∧ a` of `S⁰ ∧ A₊`. -/
abbrev unitPoint (a : A) : (suspension A).X 0 :=
  point ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)) a

/-- `v ∧ a = σ(0 ∧ a, v)`. -/
theorem point_eq_σ (a : A) {n : ℕ} (v : OnePoint (Fin n → ℝ)) :
    point v a = (suspension A).σ 0 n n (Nat.zero_add n) (unitPoint a) v :=
  congrArg (Quot.mk _) (Prod.ext (FurtherTheory.SphereRing.sphereSmash_zero v).symm rfl)

/-- A bimorphism out of two suspension spectra is determined by its values on the points `0 ∧ a`
and `0 ∧ b`. -/
theorem bimorphism_point (b : Bimorphism (suspension A) (suspension B) Z) {n m k : ℕ}
    (h : n + m = k) (v : OnePoint (Fin n → ℝ)) (w : OnePoint (Fin m → ℝ)) (x : A) (y : B) :
    b.map n m k h (point v x) (point w y) = Z.σ 0 k k (Nat.zero_add k)
      (b.map 0 0 0 rfl (unitPoint x) (unitPoint y)) (sphereSmash n m k h v w) := by
  rw [point_eq_σ x v, point_eq_σ y w, b.map_σ_right n 0 m m n k _ h rfl h,
    b.map_σ_left 0 0 n n 0 n (Nat.zero_add n) rfl rfl (Nat.zero_add n) 1 (fun a c d => by
      rw [OneMemClass.coe_one, Matrix.one_mulVec]
      funext i
      simp [Fin.append_left_nil, Fin.append_right_nil]), Z.act_one]
  exact σ_σ_zero _ h v w

/-- If `C` is the compactly generated product of `A` and `B`, the pairing of suspension spectra with
values in `Σ^∞ C₊` is universal. -/
theorem suspensionBimorphism_universal [IsGeneratedBy KTest.{0} A] [IsGeneratedBy KTest.{0} B]
    [IsGeneratedBy KTest.{0} C] (e : C ≃ A × B) (he : Continuous e) (he' : KContinuous.{0} e.symm) :
    Function.Bijective fun φ : suspension C ⟶ Z =>
      (suspensionBimorphism (f := fun a b => e.symm (a, b)) he').postcomp φ := by
  constructor
  · intro φ ψ h
    refine OrthogonalSpectrum.hom_ext (funext fun k => funext fun z => ?_)
    obtain rfl | ⟨v, c, rfl⟩ := suspension_cases z
    · rw [φ.f_base, ψ.f_base]
    · have h' := congrArg (fun b => b.map 0 k k (Nat.zero_add k) (unitPoint (e c).1)
        (point v (e c).2)) h
      have e' : suspensionPairing (fun a b => e.symm (a, b)) 0 k k (Nat.zero_add k)
          (unitPoint (e c).1) (point v (e c).2) = point v c :=
        congrArg (Quot.mk _) (Prod.ext (FurtherTheory.SphereRing.sphereSmash_zero v)
          (congrArg Sum.inl (e.symm_apply_apply c)))
      rw [← e']
      exact h'
  · intro b
    have hu : ∀ {D : Type} [TopologicalSpace D], Continuous fun d : D => unitPoint d :=
      continuous_quot_mk.comp (continuous_const.prodMk continuous_inl)
    refine ⟨suspensionDesc ⟨fun c => b.map 0 0 0 rfl (unitPoint (e c).1) (unitPoint (e c).2),
      (IsGeneratedBy.continuous_iff KTest.{0} _).2 fun K g => b.continuous_map 0 0 0 rfl
        ⟨fun z => (unitPoint (e (g z)).1, unitPoint (e (g z)).2),
          (hu.comp (he.comp g.continuous).fst).prodMk (hu.comp (he.comp g.continuous).snd)⟩⟩, ?_⟩
    refine bimorphism_ext (funext fun n => funext fun m => funext fun k => funext fun h =>
      funext fun x => funext fun y => ?_)
    obtain rfl | ⟨v, a, rfl⟩ := suspension_cases x
    · rw [(b.map_base n m k h ((suspension A).base n) y).1]
      exact ((Bimorphism.postcomp _ _).map_base n m k h ((suspension A).base n) y).1
    obtain rfl | ⟨w, c, rfl⟩ := suspension_cases y
    · rw [(b.map_base n m k h _ ((suspension B).base m)).2]
      exact ((Bimorphism.postcomp _ _).map_base n m k h _ ((suspension B).base m)).2
    refine Eq.trans ?_ (bimorphism_point b h v w a c).symm
    exact congrArg (fun p : A × B => Z.σ 0 k k (Nat.zero_add k)
      (b.map 0 0 0 rfl (unitPoint p.1) (unitPoint p.2)) (sphereSmash n m k h v w))
        (e.apply_symm_apply (a, c))

/-- For compactly generated weak Hausdorff spaces `A` and `B` with the compactly generated product
`C`, the suspension spectrum of `C` is a smash product of those of `A` and `B`. -/
def suspensionProduct [IsGeneratedBy KTest.{0} A] [IsGeneratedBy KTest.{0} B]
    [IsGeneratedBy KTest.{0} C] [hA : WeakHausdorffSpace.{0} A] [hB : WeakHausdorffSpace.{0} B]
    (e : C ≃ A × B) (he : Continuous e) (he' : KContinuous.{0} e.symm) :
    OrthogonalSpectrum.SmashProduct (suspension A) (suspension B) where
  spectrum := suspension C
  convenient := by
    have : WeakHausdorffSpace.{0} C := KTopStar.wh_of_jointly_injective
      (X := GeneratedByTopCat.of (X := KTest.{0}) C)
      (C := fun b : Bool => cond b (GeneratedByTopCat.of (X := KTest.{0}) A)
        (GeneratedByTopCat.of B)) (fun b => by cases b; exacts [hB, hA])
      (fun b => match b with
        | true => KTop.mk (fun c => (e c).1) he.fst
        | false => KTop.mk (fun c => (e c).2) he.snd)
      fun _ _ h => e.injective (Prod.ext (h true) (h false))
    exact hasConvenientLevels_suspension C
  ι := suspensionBimorphism he'
  universal _ _ := suspensionBimorphism_universal e he he'

variable (A B) in
/-- For discrete spaces `A` and `B`, the suspension spectrum of `A × B` is a smash product of those
of `A` and `B`. -/
def discreteProduct [DiscreteTopology A] [DiscreteTopology B] :
    OrthogonalSpectrum.SmashProduct (suspension A) (suspension B) :=
  have hk : ∀ (D : Type) [TopologicalSpace D] [DiscreteTopology D], IsGeneratedBy KTest.{0} D :=
    fun D => (KTop.isGeneratedBy_iff D).2 inferInstance
  have hw : ∀ (D : Type) [TopologicalSpace D] [DiscreteTopology D], WeakHausdorffSpace.{0} D :=
    fun _ => ⟨fun _ _ => isClosed_discrete _⟩
  have := hk A
  have := hk B
  have := hk (A × B)
  have := hw A
  have := hw B
  suspensionProduct (Equiv.refl (A × B)) continuous_id continuous_id.continuousGeneratedBy

theorem discreteProduct_map [DiscreteTopology A] [DiscreteTopology B] {n m k : ℕ} (h : n + m = k)
    (v : OnePoint (Fin n → ℝ)) (w : OnePoint (Fin m → ℝ)) (a : A) (b : B) :
    (discreteProduct A B).ι.map n m k h (point v a) (point w b) =
      point (sphereJoin h v w) (a, b) := by
  rw [← sphereSmash_eq_sphereJoin]
  rfl

end ComplementaryLemmas.OrthogonalSmash
