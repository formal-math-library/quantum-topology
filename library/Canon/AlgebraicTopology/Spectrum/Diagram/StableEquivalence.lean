import Canon.AlgebraicTopology.HomotopyLimit.Pullback
import Canon.AlgebraicTopology.LoopSpace.Recognition
import Canon.AlgebraicTopology.Spectrum.Diagram.LevelModel
import Canon.AlgebraicTopology.Spectrum.Sequential
import Canon.Topology.Homotopy.Basic
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.Topology.Compactification.OnePoint.Sphere
/-!
# Stable equivalences of diagram spectra

Spaces of based maps out of spheres, the adjoint structure maps of a diagram spectrum, free diagram
spectra on spheres with the maps between them, and stable equivalences.
-/

open CategoryTheory OnePoint unitInterval Real

noncomputable section

universe u

/-- The weak homotopy equivalences of `TopCat` (`ContinuousMap.IsWeakHomotopyEquiv`).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 8.3(iii).
Catalogue: ht-def-stable-equivalence-2. -/
def TopCat.weakHomotopyEquivalences : MorphismProperty TopCat.{u} := fun _ _ f =>
  f.hom.IsWeakHomotopyEquiv

/-- `ΩᵐY = Map_*(Sᵐ, Y)`: based maps `OnePoint ℝᵐ → Y` sending `∞` to `y`, compact-open topology.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §4, unnumbered (p. 12, prose).
Catalogue: ht-def-spectrum-10. -/
abbrev SphereLoopSpace (m : ℕ) {Y : Type u} [TopologicalSpace Y] (y : Y) : Type u :=
  ContinuousMap.BasedMap (∞ : OnePoint (Fin m → ℝ)) y

/-- The homeomorphism `S¹ = OnePoint ℝ ≅ {v ∈ ℝ² | ‖v‖ = 1}` (Mathlib's stereographic one).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 8.3(ii).
Catalogue: ht-def-stable-weak-equivalence. -/
def OnePoint.equivUnitCircle :
    OnePoint (Fin 1 → ℝ) ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  onePointEquivSphereOfFinrankEq (by simp only [Module.finrank_fintype_fun_eq_card,
    Fintype.card_unique, Nat.reduceAdd, finrank_euclideanSpace, Fintype.card_fin])

/-- The suspension coordinate `c : I → S¹`, `t ↦ e⁻¹(e^{2πit} · e(∞))`, a loop of degree one at `∞`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 8.3(ii).
Catalogue: ht-def-stable-weak-equivalence. -/
def suspensionCoordinate : {c : C(I, OnePoint (Fin 1 → ℝ)) // c 0 = ∞ ∧ c 1 = ∞} :=
  have h (z : Circle) : Complex.orthonormalBasisOneI.repr ((z : ℂ) *
      Complex.orthonormalBasisOneI.repr.symm (OnePoint.equivUnitCircle ∞)) ∈ Metric.sphere 0 1 := by
    simp only [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, norm_mul, Circle.norm_coe,
      norm_eq_of_mem_sphere, one_mul]
  ⟨(OnePoint.equivUnitCircle.symm : C(_, _)).comp (ContinuousMap.comp (⟨fun z => ⟨_, h z⟩,
    Continuous.subtype_mk (f := fun z : Circle => Complex.orthonormalBasisOneI.repr ((z : ℂ) *
      Complex.orthonormalBasisOneI.repr.symm (OnePoint.equivUnitCircle ∞)))
      (Complex.orthonormalBasisOneI.repr.continuous.comp (continuous_subtype_val.mul
        continuous_const)) h⟩ : C(Circle, Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
      (Circle.exp.comp ⟨fun t : I => 2 * π * (t : ℝ), by fun_prop⟩)),
    OnePoint.equivUnitCircle.symm_apply_eq.2 (Subtype.ext (by
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, Set.Icc.coe_zero, mul_zero,
        Circle.exp_zero]
      change Complex.orthonormalBasisOneI.repr (((1 : Circle) : ℂ) * _) = _
      rw [Circle.coe_one, one_mul, LinearIsometryEquiv.apply_symm_apply])),
    OnePoint.equivUnitCircle.symm_apply_eq.2 (Subtype.ext (by
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, Set.Icc.coe_one, mul_one,
        Circle.exp_two_pi]
      change Complex.orthonormalBasisOneI.repr (((1 : Circle) : ℂ) * _) = _
      rw [Circle.coe_one, one_mul, LinearIsometryEquiv.apply_symm_apply]))⟩

namespace MatrixGroupSpectrum

variable {G : ∀ n : ℕ, Submonoid (Matrix (Fin n) (Fin n) ℝ)}

/-- The adjoint structure map `σ̃ : Xₙ → ΩᵐXₙ₊ₘ`, `x ↦ (v ↦ σ(x, v))` (`V = ℝⁿ ⊆ W = ℝⁿ⁺ᵐ`).
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §4, unnumbered (p. 12, prose).
Catalogue: ht-def-spectrum-10. -/
def adjointStructureMap (X : MatrixGroupSpectrum.{u} ℝ G) (n m : ℕ) :
    C(X.X n, SphereLoopSpace m (X.base (n + m))) :=
  ⟨fun x => ⟨ContinuousMap.curry ⟨fun p : X.X n × OnePoint (Fin m → ℝ) => X.σ n m _ rfl p.1 p.2,
    X.continuous_σ n m _ rfl⟩ x, X.σ_infty n m _ rfl x⟩,
    (ContinuousMap.curry _).continuous.subtype_mk _⟩

/-- The level equivalences of Convention 8.2 for the weak homotopy equivalences of spaces.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 8.3(iii).
Catalogue: ht-def-stable-equivalence-2. -/
abbrev levelWeakHomotopyEquivalences : MorphismProperty (MatrixGroupSpectrum.{u} ℝ G) :=
  letI : HomotopicalAlgebra.CategoryWithWeakEquivalences TopCat.{u} :=
    ⟨TopCat.weakHomotopyEquivalences⟩
  HomotopicalAlgebra.levelWeakEquivalences fun n : ℕ => spaceEval n

variable (G) in
/-- A free `D`-spectrum `F_n Sᵏ`: a unit `Sᵏ → (F_n Sᵏ)ₙ` through which based maps `Sᵏ → Yₙ`
extend uniquely to maps `F_n Sᵏ → Y`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 8.4.
Catalogue: ht-con-the-map-n-f-n-1-s-1-f-n-s-0. -/
structure FreeOnSphere (n k : ℕ) where
  obj : MatrixGroupSpectrum.{u} ℝ G
  unit : C(OnePoint (Fin k → ℝ), obj.X n)
  unit_infty : unit ∞ = obj.base n
  lift {Y : MatrixGroupSpectrum.{u} ℝ G} (g : C(OnePoint (Fin k → ℝ), Y.X n)) : g ∞ = Y.base n →
    (obj ⟶ Y)
  lift_unit {Y : MatrixGroupSpectrum.{u} ℝ G} (g : C(OnePoint (Fin k → ℝ), Y.X n)) (hg) v :
    (lift g hg).f n (unit v) = g v
  lift_unique {Y : MatrixGroupSpectrum.{u} ℝ G} (g : C(OnePoint (Fin k → ℝ), Y.X n)) (hg)
    (φ : obj ⟶ Y) : (∀ v, φ.f n (unit v) = g v) → φ = lift g hg

/-- `λ_n : F_{n+1}S¹ → F_nS⁰`, adjoint to `S¹ → (F_nS⁰)ₙ₊₁`, `v ↦ σ(η(1), v)` (`1 ∈ S⁰` not `∞`).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 8.4.
Catalogue: ht-con-the-map-n-f-n-1-s-1-f-n-s-0. -/
def lambda {n : ℕ} (P : FreeOnSphere.{u} G (n + 1) 1) (Q : FreeOnSphere.{u} G n 0) :
    P.obj ⟶ Q.obj :=
  P.lift ⟨fun v => Q.obj.σ n 1 (n + 1) rfl (Q.unit ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))) v,
    (Q.obj.continuous_σ n 1 _ rfl).comp (continuous_const.prodMk continuous_id)⟩
    (Q.obj.σ_infty n 1 _ rfl _)

variable (G) in
/-- The functor `R = F_S(F_1S¹, -)` with `λ^* : X → RX`, as identified by its levels: natural
homeomorphisms `(RX)ₘ ≅ ΩXₘ₊₁` under which `λ^*` is `σ̃ : Xₘ → ΩXₘ₊₁` and `Gₘ` acts on loops
through `A ↦ A ⊕ 1`. The structure maps of `RX` are not identified (function spectra are missing).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, proof of Proposition 8.8.
Catalogue: ht-con-the-functor-r-and-its-iterates-r-n. -/
structure ShiftedLoopFunctor where
  obj : MatrixGroupSpectrum.{u} ℝ G ⥤ MatrixGroupSpectrum.{u} ℝ G
  levelHomeo (X : MatrixGroupSpectrum.{u} ℝ G) (m : ℕ) :
    (obj.obj X).X m ≃ₜ SphereLoopSpace 1 (X.base (m + 1))
  levelHomeo_natural {X Y : MatrixGroupSpectrum.{u} ℝ G} (f : X ⟶ Y) (m : ℕ) ω :
    (levelHomeo Y m ((obj.map f).f m ω)).1 =
      (⟨f.f (m + 1), f.continuous_f _⟩ : C(X.X (m + 1), Y.X (m + 1))).comp (levelHomeo X m ω).1
  lambdaStar : 𝟭 _ ⟶ obj
  levelHomeo_lambdaStar (X : MatrixGroupSpectrum.{u} ℝ G) (m : ℕ) (x : X.X m) :
    levelHomeo X m ((lambdaStar.app X).f m x) = X.adjointStructureMap m 1 x
  levelHomeo_act (X : MatrixGroupSpectrum.{u} ℝ G) (m : ℕ) (A : G m) (C : G (m + 1)) :
    (C : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) = blockMatrix rfl A.1 1 → ∀ ω s,
      (levelHomeo X m ((obj.obj X).act m A ω)).1 s = X.act (m + 1) C ((levelHomeo X m ω).1 s)

/-- The iterates `Rⁿ`, `Rⁿ⁺¹X = Rⁿ(RX)`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, proof of Proposition 8.8.
Catalogue: ht-con-the-functor-r-and-its-iterates-r-n. -/
def ShiftedLoopFunctor.iter (R : ShiftedLoopFunctor.{u} G) :
    ℕ → (MatrixGroupSpectrum.{u} ℝ G ⥤ MatrixGroupSpectrum.{u} ℝ G)
  | 0 => 𝟭 _
  | n + 1 => R.obj ⋙ R.iter n

/-- `Rⁿλ^* : RⁿX → Rⁿ⁺¹X`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, proof of Proposition 8.8.
Catalogue: ht-con-the-functor-r-and-its-iterates-r-n. -/
def ShiftedLoopFunctor.iterLambda (R : ShiftedLoopFunctor.{u} G) (n : ℕ) :
    R.iter n ⟶ R.iter (n + 1) :=
  Functor.whiskerRight R.lambdaStar (R.iter n)

end MatrixGroupSpectrum

/-- The reduced telescope `(⊔ₙ Aₙ × I)/((x, 1) ∼ (fₙ x, 0), {aₙ} × I ∼ ∗)` of based spaces.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, proof of Proposition 8.8.
Catalogue: ht-con-the-functor-q-stable-replacement-telescope-of-the-r-n. -/
abbrev ContinuousMap.ReducedMappingTelescope {A : ℕ → Type u} [∀ n, TopologicalSpace (A n)]
    (a : ∀ n, A n) (f : ∀ n, C(A n, A (n + 1))) : Type u :=
  Quot fun p q : Σ n, A n × I => (∃ n x, p = ⟨n, (x, 1)⟩ ∧ q = ⟨n + 1, (f n x, 0)⟩) ∨
    (p.2.1 = a p.1 ∧ q.2.1 = a q.1)

/-- The map of reduced telescopes `[j, y, t] ↦ [j, gⱼ y, t]` of based maps `gⱼ : Aⱼ → Bⱼ` commuting
with the bonding maps.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, proof of Proposition 8.8.
Catalogue: ht-con-the-functor-q-stable-replacement-telescope-of-the-r-n. -/
def ContinuousMap.ReducedMappingTelescope.map {A B : ℕ → Type u} [∀ n, TopologicalSpace (A n)]
    [∀ n, TopologicalSpace (B n)] {a : ∀ n, A n} {b : ∀ n, B n} {f : ∀ n, C(A n, A (n + 1))}
    {f' : ∀ n, C(B n, B (n + 1))} (g : ∀ n, A n → B n) (hg : ∀ n, g n (a n) = b n)
    (hgf : ∀ n x, g (n + 1) (f n x) = f' n (g n x)) :
    ContinuousMap.ReducedMappingTelescope a f → ContinuousMap.ReducedMappingTelescope b f' :=
  Quot.map (fun p => ⟨p.1, (g p.1 p.2.1, p.2.2)⟩) fun p q h => by
    rcases h with ⟨n, x, rfl, rfl⟩ | ⟨h₁, h₂⟩
    · exact Or.inl ⟨n, g n x, rfl, by rw [hgf]⟩
    · exact Or.inr ⟨(congrArg (g p.1) h₁).trans (hg p.1), (congrArg (g q.1) h₂).trans (hg q.1)⟩

namespace MatrixGroupSpectrum

variable {G : ∀ n : ℕ, Submonoid (Matrix (Fin n) (Fin n) ℝ)}

/-- The functor `Q = hocolim Rⁿ` with `ι : X → QX`: `(QX)ₘ` is the reduced telescope of
`Xₘ → (RX)ₘ → (R²X)ₘ → ⋯` along `(Rʲλ^*)ₘ`, naturally in `X`, `ι` the inclusion of `Xₘ` at the
start, and the structure maps and `Gₘ`-actions of `QX` those of the `RʲX` stagewise.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, proof of Proposition 8.8.
Catalogue: ht-con-the-functor-q-stable-replacement-telescope-of-the-r-n. -/
structure StableReplacement (R : ShiftedLoopFunctor.{u} G) where
  obj : MatrixGroupSpectrum.{u} ℝ G ⥤ MatrixGroupSpectrum.{u} ℝ G
  ι : 𝟭 _ ⟶ obj
  levelHomeo (X : MatrixGroupSpectrum.{u} ℝ G) (m : ℕ) : (obj.obj X).X m ≃ₜ
    ContinuousMap.ReducedMappingTelescope (fun j => ((R.iter j).obj X).base m)
      fun j => ⟨((R.iterLambda j).app X).f m, ((R.iterLambda j).app X).continuous_f m⟩
  levelHomeo_ι (X : MatrixGroupSpectrum.{u} ℝ G) (m : ℕ) (x : X.X m) :
    levelHomeo X m ((ι.app X).f m x) = Quot.mk _ ⟨0, (x, 0)⟩
  levelHomeo_natural {X Y : MatrixGroupSpectrum.{u} ℝ G} (f : X ⟶ Y) (m : ℕ) w :
    levelHomeo Y m ((obj.map f).f m w) = ContinuousMap.ReducedMappingTelescope.map
      (fun j => ((R.iter j).map f).f m) (fun j => ((R.iter j).map f).f_base m)
      (fun j x => by exact (congrArg (fun φ : (R.iter j).obj X ⟶ (R.iter (j + 1)).obj Y =>
        φ.f m x) ((R.iterLambda j).naturality f)).symm) (levelHomeo X m w)
  levelHomeo_σ (X : MatrixGroupSpectrum.{u} ℝ G) (m p : ℕ) w (v : OnePoint (Fin p → ℝ)) :
    levelHomeo X (m + p) ((obj.obj X).σ m p (m + p) rfl w v) =
      ContinuousMap.ReducedMappingTelescope.map
        (fun j y => ((R.iter j).obj X).σ m p (m + p) rfl y v)
        (fun j => ((R.iter j).obj X).σ_base m p _ rfl v)
        (fun j x => by exact (((R.iterLambda j).app X).f_σ m p _ rfl x v).symm)
        (levelHomeo X m w)
  levelHomeo_act (X : MatrixGroupSpectrum.{u} ℝ G) (m : ℕ) (A : G m) w :
    levelHomeo X m ((obj.obj X).act m A w) = ContinuousMap.ReducedMappingTelescope.map
      (fun j => ((R.iter j).obj X).act m A) (fun j => ((R.iter j).obj X).act_base m A)
      (fun j x => by exact (((R.iterLambda j).app X).f_act m A x).symm) (levelHomeo X m w)

/-- The canonical maps `μ : Xₚ ∧ Y_q → Z_{p+q}` of a pairing (for `Z = X ∧_S Y`): a bimorphism,
i.e. based, continuous, `Gₚ × G_q`-equivariant (through `A ⊕ B`), compatible with the maps `σ` in
the second variable, and in the first up to the block permutation `1 ⊕ χ_{q,r}` of
`ℝᵖ ⊕ ℝ^q ⊕ ℝʳ ≅ ℝᵖ ⊕ ℝʳ ⊕ ℝ^q` (a condition only when that permutation lies in `G`, e.g. for
`permGroup ≤ G`).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §11, unnumbered,
display (11.8).
Catalogue: ht-con-comparison-weak-map-ux-uy-u-x-s-y-between-the-naive-and-d-sp. -/
structure Pairing (X Y Z : MatrixGroupSpectrum.{u} ℝ G) where
  μ (p q : ℕ) : X.X p → Y.X q → Z.X (p + q)
  continuous_μ (p q : ℕ) : Continuous fun r : X.X p × Y.X q => μ p q r.1 r.2
  μ_base (p q : ℕ) x y : μ p q (X.base p) y = Z.base _ ∧ μ p q x (Y.base q) = Z.base _
  μ_act (p q : ℕ) (A : G p) (B : G q) (C : G (p + q)) :
    (C : Matrix (Fin (p + q)) (Fin (p + q)) ℝ) = blockMatrix rfl A.1 B.1 → ∀ x y,
      μ p q (X.act p A x) (Y.act q B y) = Z.act (p + q) C (μ p q x y)
  σ_μ (p q r : ℕ) x y v :
    Z.σ (p + q) r (p + (q + r)) (by omega) (μ p q x y) v = μ p (q + r) x (Y.σ q r _ rfl y v)
  μ_σ (p q r : ℕ) (C : G (p + r + q)) :
    (C : Matrix (Fin (p + r + q)) (Fin (p + r + q)) ℝ) =
      blockMatrix (show p + (q + r) = p + r + q by omega) 1
        (Equiv.Perm.permMatrix ℝ ((finCongr (Nat.add_comm q r)).trans finAddFlip)) →
    ∀ x y v, μ (p + r) q (X.σ p r (p + r) rfl x v) y =
      Z.act (p + r + q) C (Z.σ (p + q) r (p + r + q) (by omega) (μ p q x y) v)

variable {X Y Z : MatrixGroupSpectrum.{u} ℝ G}

/-- `φ₂ₙ : (UX ∧ UY)₂ₙ = Xₙ ∧ Yₙ → Z₂ₙ`, induced by `μ`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §11, unnumbered,
display (11.8).
Catalogue: ht-con-comparison-weak-map-ux-uy-u-x-s-y-between-the-naive-and-d-sp. -/
def Pairing.comparisonEven (P : Pairing X Y Z) (n : ℕ) :
    C(SmashProduct (X.base n) (Y.base n), Z.X (n + n)) :=
  have h (r : X.X n × Y.X n) (hr : r.1 = X.base n ∨ r.2 = Y.base n) : P.μ n n r.1 r.2 = Z.base _ :=
    hr.elim (fun e => by rw [e]; exact (P.μ_base n n r.1 r.2).1) fun e => by
      rw [e]; exact (P.μ_base n n r.1 r.2).2
  ⟨Quot.lift (fun r => P.μ n n r.1 r.2) fun a b hab => (h a hab.1).trans (h b hab.2).symm,
    continuous_quot_lift _ (P.continuous_μ n n)⟩

/-- `φ₂ₙ₊₁ : Σ(Xₙ ∧ Yₙ) → Z₂ₙ₊₁`, `[w, t] ↦ σ(φ₂ₙ w, c t)`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §11, unnumbered,
display (11.8).
Catalogue: ht-con-comparison-weak-map-ux-uy-u-x-s-y-between-the-naive-and-d-sp. -/
def Pairing.comparisonOdd (P : Pairing X Y Z) (n : ℕ) : C((PointedTopCat.suspension.obj
    (PointedTopCat.of _ (SmashProduct.base (X.base n) (Y.base n)))).right, Z.X (n + n + 1)) :=
  have h (q : SmashProduct (X.base n) (Y.base n) × I)
      (hq : PointedTopCat.SuspensionCollapsed (SmashProduct.base _ _) q) :
      Z.σ (n + n) 1 _ rfl (P.comparisonEven n q.1) (suspensionCoordinate.1 q.2) =
        Z.base _ := by
    rcases hq with e | e | e
    · rw [e]
      exact (congrArg (fun z => Z.σ (n + n) 1 _ rfl z _)
        (P.μ_base n n (X.base n) (Y.base n)).1).trans
        (Z.σ_base _ _ _ _ _)
    all_goals
      simp only [e, suspensionCoordinate.2.1, suspensionCoordinate.2.2]
      exact Z.σ_infty _ _ _ _ _
  ⟨Quot.lift (fun q => Z.σ (n + n) 1 _ rfl (P.comparisonEven n q.1) (suspensionCoordinate.1 q.2))
    (fun a b hab => (h a hab.1).trans (h b hab.2).symm), continuous_quot_lift _
      ((Z.continuous_σ _ 1 _ rfl).comp (((P.comparisonEven n).continuous.comp continuous_fst).prodMk
        (suspensionCoordinate.1.continuous.comp continuous_snd)))⟩

end MatrixGroupSpectrum
