import Canon.AlgebraicTopology.Spectrum.Diagram.StableModel
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.CompactOpen

open CategoryTheory OnePoint Topology MatrixGroupSpectrum

noncomputable section

universe u

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Diagram.StableModel

variable {G : ∀ n : ℕ, Submonoid (Matrix (Fin n) (Fin n) ℝ)}

/-- Morphisms of `D`-spectra are determined by their levelwise maps. -/
theorem hom_ext {X Y : MatrixGroupSpectrum.{u} ℝ G} {φ ψ : X ⟶ Y} (h : φ.f = ψ.f) : φ = ψ := by
  obtain ⟨f, _, _, _, _⟩ := φ
  obtain ⟨g, _, _, _, _⟩ := ψ
  cases h
  rfl

/-- `A₊ = A ⊕ ∗`, based at the added point. -/
abbrev plusBase (A : Type u) : A ⊕ PUnit.{u + 1} := Sum.inr PUnit.unit

/-- The level `m` of `X ∧ A₊`: the smash product `Xₘ ∧ A₊`. -/
abbrev Level (X : MatrixGroupSpectrum.{u} ℝ G) (A : TopCat.{u}) (m : ℕ) : Type u :=
  SmashProduct (X.base m) (plusBase A)

theorem smash_sound {P Q : Type*} {p₀ : P} {q₀ : Q} {p p' : P} {q q' : Q}
    (h : p = p₀ ∨ q = q₀) (h' : p' = p₀ ∨ q' = q₀) :
    SmashProduct.mk p₀ q₀ p q = SmashProduct.mk p₀ q₀ p' q' :=
  Quot.sound ⟨h, h'⟩

/-- `SmashProduct.map` of continuous maps is continuous. -/
theorem continuous_smashMap {P P' Q Q' : Type*} [TopologicalSpace P] [TopologicalSpace P']
    [TopologicalSpace Q] [TopologicalSpace Q'] {p₀ : P} {q₀ : Q} {p₀' : P'} {q₀' : Q'}
    {f : P → P'} {g : Q → Q'} (hf : Continuous f) (hg : Continuous g) (hf₀ : f p₀ = p₀')
    (hg₀ : g q₀ = q₀') : Continuous (SmashProduct.map f g hf₀ hg₀) :=
  continuous_quot_lift _ (continuous_quot_mk.comp (hf.prodMap hg))

/-- `x ∧ ∗ ↦ x`, `x ∧ + ↦ ∗`: the inverse of `X → X ∧ ∗₊`, levelwise. -/
def unitInvFun (X : MatrixGroupSpectrum.{u} ℝ G) (m : ℕ) :
    Level X (TopCat.of PUnit.{u + 1}) m → X.X m :=
  Quot.lift (fun q => Sum.elim (fun _ => q.1) (fun _ => X.base m) q.2) fun
    | (x, a), (y, b), ⟨h, h'⟩ => by
      rcases a with a | a <;> rcases b with b | b <;>
        simp_all [Sum.elim_inl, Sum.elim_inr]

theorem continuous_unitInvFun (X : MatrixGroupSpectrum.{u} ℝ G) (m : ℕ) :
    Continuous (unitInvFun X m) := by
  refine continuous_quot_lift _ ?_
  have : Continuous fun q : X.X m × (PUnit.{u + 1} ⊕ PUnit.{u + 1}) =>
      Sum.elim (fun p : X.X m × PUnit.{u + 1} => p.1) (fun _ => X.base m)
        (Homeomorph.prodSumDistrib q) :=
    (continuous_fst.sumElim continuous_const).comp (Homeomorph.continuous _)
  convert this using 2 with q
  obtain ⟨x, a | a⟩ := q <;> rfl

variable [hG : ∀ n, LocallyCompactSpace (G n)]

/-- The `D`-spectrum `X ∧ A₊`: levels `Xₘ ∧ A₊`, `σ(x ∧ a, v) = σ(x, v) ∧ a`, `B(x ∧ a) = Bx ∧ a`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 9.3. -/
def smashPlus (X : MatrixGroupSpectrum.{u} ℝ G) (A : TopCat.{u}) :
    MatrixGroupSpectrum.{u} ℝ G where
  X m := Level X A m
  base _ := SmashProduct.base _ _
  act n B := SmashProduct.map (X.act n B) id (X.act_base n B) rfl
  σ n p k h w v := SmashProduct.map (X.σ n p k h · v) id (X.σ_base n p k h v) rfl w
  act_one n := Quot.ind fun q => congrArg (Quot.mk _) (Prod.ext (X.act_one n q.1) rfl)
  act_mul n B C := Quot.ind fun q => congrArg (Quot.mk _) (Prod.ext (X.act_mul n B C q.1) rfl)
  act_base n B := congrArg (Quot.mk _) (Prod.ext (X.act_base n B) rfl)
  continuous_act n := isQuotientMap_quot_mk.continuous_lift_prod_right
    (continuous_quot_mk.comp (((X.continuous_act n).comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd)))
  continuous_σ n p k h := isQuotientMap_quot_mk.continuous_lift_prod_left
    (continuous_quot_mk.comp (((X.continuous_σ n p k h).comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
        (continuous_snd.comp continuous_fst)))
  σ_base n p k h v := congrArg (Quot.mk _) (Prod.ext (X.σ_base n p k h v) rfl)
  σ_infty n p k h := Quot.ind fun q => smash_sound (Or.inl (X.σ_infty n p k h q.1)) (Or.inl rfl)
  σ_zero n := Quot.ind fun q => congrArg (Quot.mk _) (Prod.ext (X.σ_zero n q.1) rfl)
  σ_assoc n m p k l h₁ h₂ := Quot.ind fun q a b =>
    congrArg (Quot.mk _) (Prod.ext (X.σ_assoc n m p k l h₁ h₂ q.1 a b) rfl)
  σ_equivariant n m k h B B' C hC := Quot.ind fun q v =>
    congrArg (Quot.mk _) (Prod.ext (X.σ_equivariant n m k h B B' C hC q.1 v) rfl)

/-- `f ∧ A₊ : X ∧ A₊ → Y ∧ A₊`. -/
def smashPlusMapLeft {X Y : MatrixGroupSpectrum.{u} ℝ G} (f : X ⟶ Y) (A : TopCat.{u}) :
    smashPlus X A ⟶ smashPlus Y A :=
  ⟨fun m => SmashProduct.map (f.f m) id (f.f_base m) rfl,
    fun m => continuous_smashMap (f.continuous_f m) continuous_id _ _,
    fun m => congrArg (Quot.mk _) (Prod.ext (f.f_base m) rfl),
    fun n B => Quot.ind fun q => congrArg (Quot.mk _) (Prod.ext (f.f_act n B q.1) rfl),
    fun n p k h => Quot.ind fun q v => congrArg (Quot.mk _) (Prod.ext (f.f_σ n p k h q.1 v) rfl)⟩

/-- `X ∧ g₊ : X ∧ A₊ → X ∧ B₊`. -/
def smashPlusMapRight (X : MatrixGroupSpectrum.{u} ℝ G) {A B : TopCat.{u}} (g : A ⟶ B) :
    smashPlus X A ⟶ smashPlus X B :=
  ⟨fun _ => SmashProduct.map id (Sum.map g.hom id) rfl rfl,
    fun _ => continuous_smashMap continuous_id (g.hom.continuous.sumMap continuous_id) _ _,
    fun _ => rfl, fun _ _ => Quot.ind fun _ => rfl, fun _ _ _ _ => Quot.ind fun _ _ => rfl⟩

/-- `A ↦ X ∧ A₊`. -/
def smashPlusFunctor (X : MatrixGroupSpectrum.{u} ℝ G) :
    TopCat.{u} ⥤ MatrixGroupSpectrum.{u} ℝ G where
  obj A := smashPlus X A
  map g := smashPlusMapRight X g
  map_id A := hom_ext (funext fun _ => funext (Quot.ind fun q => by
    obtain ⟨x, a | a⟩ := q <;> rfl))
  map_comp g g' := hom_ext (funext fun _ => funext (Quot.ind fun q => by
    obtain ⟨x, a | a⟩ := q <;> rfl))

/-- The bifunctor `(X, A) ↦ X ∧ A₊`. -/
def smashPlusBifunctor :
    MatrixGroupSpectrum.{u} ℝ G ⥤ TopCat.{u} ⥤ MatrixGroupSpectrum.{u} ℝ G where
  obj X := smashPlusFunctor X
  map f := { app A := smashPlusMapLeft f A, naturality _ _ _ := hom_ext (funext fun _ =>
    funext (Quot.ind fun _ => rfl)) }
  map_id _ := by
    ext A
    exact hom_ext (funext fun _ => funext (Quot.ind fun _ => rfl))
  map_comp _ _ := by
    ext A
    exact hom_ext (funext fun _ => funext (Quot.ind fun _ => rfl))

/-- The natural isomorphism `X ≅ X ∧ ∗₊`, `x ↦ x ∧ ∗`. -/
def unitIso (X : MatrixGroupSpectrum.{u} ℝ G) : X ≅ smashPlus X (TopCat.of PUnit.{u + 1}) where
  hom := ⟨fun _ x => SmashProduct.mk _ _ x (Sum.inl PUnit.unit),
    fun _ => continuous_quot_mk.comp (continuous_id.prodMk continuous_const),
    fun _ => smash_sound (Or.inl rfl) (Or.inl rfl), fun _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩
  inv := ⟨unitInvFun X, continuous_unitInvFun X, fun _ => rfl,
    fun n B => Quot.ind fun q => by
      obtain ⟨x, a | a⟩ := q
      · rfl
      · exact (X.act_base n B).symm,
    fun n p k h => Quot.ind fun q v => by
      obtain ⟨x, a | a⟩ := q
      · rfl
      · exact (X.σ_base n p k h v).symm⟩
  hom_inv_id := hom_ext rfl
  inv_hom_id := hom_ext (funext fun m => funext (Quot.ind fun q => by
    obtain ⟨x, a | a⟩ := q
    · rfl
    · exact smash_sound (Or.inl rfl) (Or.inr rfl)))

/-- **The smash `X ∧ A₊` of `D`-spectra with spaces**, for any `G` with locally compact `G m`:
levels `Xₘ ∧ A₊` (identified with themselves), `X ≅ X ∧ ∗₊` by `x ↦ x ∧ ∗`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 9.3. -/
def spaceTensorOfLocallyCompact : SpaceTensor.{u} G where
  obj := smashPlusBifunctor
  levelHomeo _ _ _ := Homeomorph.refl _
  levelHomeo_mapLeft _ _ _ _ := rfl
  levelHomeo_mapRight _ _ _ _ _ _ := rfl
  levelHomeo_σ _ _ _ _ _ _ := rfl
  levelHomeo_act _ _ _ _ _ := rfl
  unit := NatIso.ofComponents unitIso fun _ => hom_ext rfl
  levelHomeo_unit _ _ _ := rfl

/-- `O(n)` is compact: it is closed and its entries lie in `[-1, 1]`. -/
theorem compactSpace_orthogonalGroup (n : ℕ) :
    CompactSpace (Matrix.orthogonalGroup (Fin n) ℝ) := by
  refine isCompact_iff_compactSpace.mp (IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc (a := (-1 : ℝ)) (b := 1))
    isClosed_unitary fun A hA i _ j _ => ?_)
  have := entry_norm_bound_of_unitary hA i j
  exact abs_le.mp (by simpa only [Real.norm_eq_abs] using this)

instance (n : ℕ) : LocallyCompactSpace (Matrix.orthogonalGroup (Fin n) ℝ) :=
  haveI := compactSpace_orthogonalGroup n
  inferInstance

/-- **Inhabitant.** The smash `X ∧ A₊` of an orthogonal spectrum `X` with a space `A` (MMSS,
Definition 9.3, for `D = 𝒥`): level `m` is the smash product `Xₘ ∧ A₊` with the quotient
topology, `O(m)` and `σ` acting on `Xₘ`, and `X ≅ X ∧ ∗₊` by `x ↦ x ∧ ∗`. -/
def orthogonalSpaceTensor :
    SpaceTensor.{u} fun n => Matrix.orthogonalGroup (Fin n) ℝ :=
  spaceTensorOfLocallyCompact

end HT.Witnesses.AlgebraicTopology.Spectrum.Diagram.StableModel

