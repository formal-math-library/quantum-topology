import Canon.AlgebraicGeometry.Perfect.Greenberg
import Canon.AlgebraicGeometry.Perfect.Basic.Sanity
import Canon.NumberTheory.ArithmeticDuality.CompactSupport.Sanity
import Canon.AlgebraicGeometry.Group.FiniteFlat.Order
import Canon.Lemmas.ComplementaryLemmas.FlatCohomology.ArtinSchreier
import Canon.Lemmas.ComplementaryLemmas.PerfectPoint
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.TensorProduct.Basis

namespace AlgebraicGeometry

universe u

open CategoryTheory Limits Opposite
open scoped TensorProduct

/-- A limit of zero objects is zero. -/
theorem isZero_limit_of_isZero {J' C : Type*} [Category J'] [Category C] [HasZeroMorphisms C]
    (D : J' ⥤ C) [HasLimit D] (h : ∀ j, IsZero (D.obj j)) : IsZero (limit D) :=
  (IsZero.iff_id_eq_zero _).2 (limit.hom_ext fun j => (h j).eq_of_tgt _ _)

/-- The `A`-points of `𝔸¹_B = Spec B[X]` are the elements of `A`. -/
noncomputable def pointsAffineLineEquiv {B : CommRingCat.{u}} (A : Under B) :
    (pointsFunctor ((algSpec B).obj (op (CommAlgCat.of B (Polynomial B))))).obj A ≃ A.right :=
  (algSpec.fullyFaithful (R := B)).homEquiv.symm.trans <| (opEquiv _ _).trans <|
    ConcreteCategory.homEquiv.trans (Polynomial.aevalEquiv B _).symm

/-- A `B`-algebra `A = 0` has exactly one `A`-point on any `Y` over `Spec B`. -/
@[instance_reducible]
noncomputable def uniquePointsOfSubsingleton {B : CommRingCat.{u}} (Y : Over (Spec B))
    (A : Under B) [Subsingleton A.right] : Unique ((pointsFunctor Y).obj A) := by
  change Unique ((algSpec B).obj (op ((commAlgCatEquivUnder B).inverse.obj A)) ⟶ Y)
  haveI : IsEmpty ((algSpec B).obj (op ((commAlgCatEquivUnder B).inverse.obj A))).left :=
    inferInstanceAs (IsEmpty (PrimeSpectrum A.right))
  exact
    { default := Over.homMk (isInitialOfIsEmpty.to _) (isInitialOfIsEmpty.hom_ext _ _)
      uniq := fun g => Over.OverMorphism.ext (isInitialOfIsEmpty.hom_ext _ _) }

/-- The terminal `B`-scheme has exactly one `A`-point. -/
@[instance_reducible]
noncomputable def uniquePointsTerminal {B : CommRingCat.{u}} (A : Under B) :
    Unique ((pointsFunctor (Over.mk (𝟙 (Spec B)))).obj A) where
  default := Over.mkIdTerminal.from _
  uniq _ := Over.mkIdTerminal.hom_ext _ _

/-- `(X ⨿ Y).right = X ⊗_B Y` for `B`-algebras `X`, `Y` (coproducts in `CommAlgCat B`). -/
noncomputable def coprodRightEquiv {B : CommRingCat.{u}} (X Y : Under B) :
    (X ⨿ Y).right ≃ (commAlgCatEquivUnder B).inverse.obj X ⊗[B]
      (commAlgCatEquivUnder B).inverse.obj Y :=
  (CommAlgCat.algEquivOfIso ((PreservesColimitPair.iso (commAlgCatEquivUnder B).inverse X Y).symm ≪≫
    colimit.isoColimitCocone ⟨_, CommAlgCat.binaryCofanIsColimit
      ((commAlgCatEquivUnder B).inverse.obj X) ((commAlgCatEquivUnder B).inverse.obj Y)⟩)).toEquiv

variable (p : ℕ) [hp : Fact p.Prime]

/-- The ring map `W_1(A) → A`, `x ↦ x₀`. -/
noncomputable def truncOneHom (A : Type u) [CommRing A] : TruncatedWittVector p 1 A →+* A where
  toFun x := x.coeff 0
  map_one' := by
    rw [← map_one (WittVector.truncate (p := p) (R := A) 1), WittVector.coeff_truncate]
    simp
  map_mul' x y := by
    obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p 1 A x
    obtain ⟨y, rfl⟩ := WittVector.truncate_surjective p 1 A y
    rw [← map_mul]
    simp only [WittVector.coeff_truncate]
    exact WittVector.mul_coeff_zero x y
  map_zero' := by simp
  map_add' x y := by
    obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p 1 A x
    obtain ⟨y, rfl⟩ := WittVector.truncate_surjective p 1 A y
    rw [← map_add]
    simp only [WittVector.coeff_truncate]
    exact WittVector.add_coeff_zero x y

/-- `W_1(A) ≅ A`, `x ↦ x₀`. -/
noncomputable def truncOneEquiv (A : Type u) [CommRing A] : TruncatedWittVector p 1 A ≃+* A :=
  RingEquiv.ofBijective (truncOneHom p A)
    ⟨fun x y h => by
      ext i
      fin_cases i
      exact h,
     fun a => ⟨TruncatedWittVector.mk p (fun _ => a), by simp [truncOneHom]⟩⟩

/-- A `B`-algebra `A` with `0 = 1` has at most one `A`-point on any `Y` over `Spec B`. -/
theorem subsingleton_pointsFunctor_of_eq {B : CommRingCat.{u}} (Y : Over (Spec B)) (A : Under B)
    (h : (0 : A.right) = 1) : Subsingleton ((pointsFunctor Y).obj A) := by
  have : IsEmpty (PrimeSpectrum A.right) :=
    ⟨fun x => x.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (h ▸ x.asIdeal.zero_mem))⟩
  exact ⟨fun f g => Over.OverMorphism.ext ((@isInitialOfIsEmpty _ this).hom_ext _ _)⟩

/-- Characterisation: `W_n(f)` acts on coordinates, `W_n(f)(a)_j = f(a_j)`. Catches a `W_n(f)`
twisted by a Frobenius or built from another map. Catalogue: nt-con-greenberg-realization. -/
theorem coeff_truncatedWittVectorMap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {n : ℕ} (x : TruncatedWittVector p n R) (j : Fin n) :
    (TruncatedWittVector.map p f x).coeff j = f (x.coeff j) := by
  obtain ⟨y, rfl⟩ := WittVector.truncate_surjective p n R x
  simp [WittVector.map_coeff]

/-- Characterisation: the `W(k)`-algebra structure of `W_i(Γ)` is `W(k) → W(Γ) → W_i(Γ)`,
coordinatewise `x_j ↦ x_j · 1_Γ`. Catches a Frobenius-twisted (`σ`-semilinear) structure map.
Catalogue: nt-con-greenberg-realization. -/
theorem coeff_truncatedFunctor_hom (k : Type u) [CommRing k] (i : ℕ) (Γ : CommAlgCat.{u} k)
    (x : WittVector p k) (j : Fin i) :
    TruncatedWittVector.coeff (p := p) j
      (show TruncatedWittVector p i Γ from ((WittVector.truncatedFunctor p k i).obj Γ).hom.hom x) =
      algebraMap k Γ (x.coeff j) := by
  change TruncatedWittVector.coeff j (WittVector.truncate i (WittVector.map _ x)) = _
  simp [WittVector.map_coeff]

/-- Characterisation: `Spec B` has exactly one `A`-point over `B` (points are `B`-morphisms).
Catches points taken as plain morphisms of schemes, forgetting the structure map to `Spec B`.
Catalogue: nt-con-greenberg-realization. -/
theorem subsingleton_pointsFunctor_terminal {B : CommRingCat.{u}} (A : Under B) :
    Subsingleton ((pointsFunctor (Over.mk (𝟙 (Spec B)))).obj A) :=
  ⟨fun f g => Over.mkIdTerminal.hom_ext f g⟩

/-- Degenerate case: `Green_0(Y)(Γ) = Y(W_0(Γ)) = Y(0)` has at most one point. Catches the level
off by one (`W_{i+1}` for `W_i`, so that `Green_0 = Y_k`). Catalogue: nt-con-greenberg-realization.
-/
theorem subsingleton_greenbergRealization_zero (k : Type u) [CommRing k]
    (Y : Over (Spec (.of (WittVector p k)))) (Γ : CommAlgCat.{u} k) :
    Subsingleton ((greenbergRealization p k 0 Y).obj Γ) := by
  refine subsingleton_pointsFunctor_of_eq Y ((WittVector.truncatedFunctor p k 0).obj Γ) ?_
  exact TruncatedWittVector.ext (p := p) fun j => j.elim0

/-- Non-instance: `∅` is not `Green_i` of the terminal `W(k)`-scheme, whose `k`-points are one
point. Catches `IsGreenbergRealization` asking only for a morphism of functors, not an iso.
Catalogue: nt-con-greenberg-realization. -/
theorem not_isGreenbergRealization_empty (k : Type u) [Field k] (i : ℕ) :
    ¬ IsGreenbergRealization p k i (Over.mk (𝟙 _)) (Over.mk (Scheme.emptyTo (Spec (.of k)))) := by
  rintro ⟨e⟩
  have g := e.inv.app (CommAlgCat.of k k) (Over.mkIdTerminal.from _)
  exact isEmptyElim (show (∅ : Scheme.{u}) from g.left (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum k))

/-- Characterisation: `Green_1(Y)(Γ) = Y(Γ)`, `Γ` a `W(k)`-algebra through `W(k) → k → Γ`.
Catches a level shift (`W_2` at level `1`) or a Frobenius-twisted structure map.
Catalogue: nt-con-greenberg-realization. -/
theorem greenbergRealization_one (k : Type u) [CommRing k] (Y : Over (Spec (.of (WittVector p k))))
    (Γ : CommAlgCat.{u} k) :
    Nonempty ((greenbergRealization p k 1 Y).obj Γ ≃ (pointsFunctor Y).obj
      (Under.mk (CommRingCat.ofHom ((algebraMap k Γ).comp WittVector.constantCoeff)))) := by
  let e : (WittVector.truncatedFunctor p k 1).obj Γ ≅
      Under.mk (CommRingCat.ofHom ((algebraMap k Γ).comp WittVector.constantCoeff)) :=
    Under.isoMk (RingEquiv.toCommRingCatIso (truncOneEquiv p Γ)) (by
      ext x
      change truncOneHom p Γ (WittVector.truncate 1 (WittVector.map (algebraMap k Γ) x)) =
        algebraMap k Γ (WittVector.constantCoeff x)
      simp [truncOneHom, WittVector.coeff_truncate, WittVector.map_coeff])
  exact ⟨((pointsFunctor Y).mapIso e).toEquiv⟩

/-- Positive instance: at level `0` the terminal `k`-scheme is `Green_0(Y)` of every `Y`
(`W_0(Γ) = 0`). Catches `IsGreenbergRealization` made unsatisfiable.
Catalogue: nt-con-greenberg-realization. -/
theorem isGreenbergRealization_zero_terminal (k : Type u) [CommRing k]
    (Y : Over (Spec (.of (WittVector p k)))) :
    IsGreenbergRealization p k 0 Y (Over.mk (𝟙 (Spec (.of k)))) := by
  have hz (Γ : CommAlgCat.{u} k) : Subsingleton ((WittVector.truncatedFunctor p k 0).obj Γ).right :=
    inferInstanceAs (Subsingleton (Fin 0 → Γ))
  refine ⟨NatIso.ofComponents (fun Γ => ?_) fun _ => ?_⟩
  · exact (@Equiv.ofUnique _ _ (uniquePointsTerminal _)
      (@uniquePointsOfSubsingleton _ Y _ (hz Γ))).toIso
  · ext x
    exact @Subsingleton.elim _
      (@Unique.instSubsingleton _ (@uniquePointsOfSubsingleton _ Y _ (hz _))) _ _

/-- Characterisation: the transition map `W_{n+1}(Γ) → W_n(Γ)` of the tower is truncation.
Catches a tower with identity or Frobenius transition maps.
Catalogue: nt-con-the-group-scheme-g-i-y-its-perfection-i-y-and-the-pro-system. -/
theorem truncatedTower_map_succ (k : Type u) [CommRing k] (n : ℕ) (Γ : CommAlgCat.{u} k)
    (w : WittVector p Γ) :
    (((WittVector.truncatedTower p k).map (homOfLE (Nat.le_add_right n 1)).op).app Γ).right.hom
      (WittVector.truncate (n + 1) w) = WittVector.truncate n w := by
  simp only [WittVector.truncatedTower, Functor.ofOpSequence_map_homOfLE_succ]
  exact TruncatedWittVector.truncate_wittVector_truncate (Nat.le_succ n) w

/-- Computed case: `G_i(𝔸¹_R)(Γ) = R ⊗_{W(k)} W_i(Γ)` (the pushout of rings). Catches a tower
constant in `i` or a level shift. Catalogue:
nt-con-the-group-scheme-g-i-y-its-perfection-i-y-and-the-pro-system. -/
theorem greenbergSystem_affineLine (k : Type u) [CommRing k] (R : Type u) [CommRing R]
    [Algebra (WittVector p k) R] (i : ℕ) (Γ : CommAlgCat.{u} k) :
    Nonempty (((greenbergSystem p k R ((algSpec (.of R)).obj
      (op (CommAlgCat.of R (Polynomial R))))).obj (op i)).obj Γ ≃
      ((Under.pushout (CommRingCat.ofHom (algebraMap (WittVector p k) R))).obj
        ((WittVector.truncatedFunctor p k i).obj Γ)).right) :=
  ⟨pointsAffineLineEquiv _⟩

/-- Degenerate case: level `0` of `G(Y)` is `Y(R ⊗ W_0(Γ)) = Y(0)`, at most a point. Catches a
tower shifted or constant in `i` (every level the special fibre `Y_k`).
Catalogue: nt-con-the-group-scheme-g-i-y-its-perfection-i-y-and-the-pro-system. -/
theorem subsingleton_greenbergSystem_zero (k : Type u) [CommRing k] (R : Type u) [CommRing R]
    [Algebra (WittVector p k) R] (Y : Over (Spec (.of R))) (Γ : CommAlgCat.{u} k) :
    Subsingleton (((greenbergSystem p k R Y).obj (op 0)).obj Γ) := by
  let X := (WittVector.truncatedFunctor p k 0).obj Γ
  let f := CommRingCat.ofHom (algebraMap (WittVector p k) R)
  refine subsingleton_pointsFunctor_of_eq Y ((Under.pushout f).obj X) ?_
  have h01 : (0 : TruncatedWittVector p 0 Γ) = 1 :=
    TruncatedWittVector.ext (p := p) fun j => j.elim0
  have g := (pushout.inl X.hom f).hom
  exact (map_zero g).symm.trans ((congrArg g h01).trans (map_one g))

/-- Non-instance: `𝔽_p[t]` is not a perfect `𝔽_p`-algebra (`t` is not a `p`-th power). Catches
⸢perfect⸣ weakened to injectivity of `x ↦ xᵖ` (reducedness).
Catalogue: nt-con-the-group-scheme-g-i-y-its-perfection-i-y-and-the-pro-system. -/
theorem perfectCommAlgCat_ne_polynomial (Γ : PerfectCommAlgCat p (ZMod p)) :
    Γ.obj ≠ CommAlgCat.of (ZMod p) (Polynomial (ZMod p)) := by
  intro h
  have hΓ := Γ.property.2
  rw [h] at hΓ
  obtain ⟨q, hq⟩ := hΓ.bijective_frobenius.2 (Polynomial.X : Polynomial (ZMod p))
  have hd := congrArg Polynomial.natDegree (show (q : Polynomial (ZMod p)) ^ p = .X from hq)
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_X] at hd
  exact hp.out.not_dvd_one ⟨_, hd.symm⟩

/-- Positive instance: `Spec k` (`k` a perfect field) is `𝔊_0(Y)` of every `Y`. Catches
`IsPerfectGreenberg` made unsatisfiable, and a perfect system constant at a non-trivial level.
Catalogue: nt-con-the-group-scheme-g-i-y-its-perfection-i-y-and-the-pro-system. -/
theorem isPerfectGreenberg_zero_terminal (k : Type u) [Field k] [CharP k p] [PerfectRing k p]
    (R : Type u) [CommRing R] [Algebra (WittVector p k) R] (Y : Over (Spec (.of R))) :
    IsPerfectGreenberg p k R 0 Y (Over.mk (𝟙 (Spec (.of k)))) := by
  have hz (Γ : CommAlgCat.{u} k) : Subsingleton ((Under.pushout (CommRingCat.ofHom
      (algebraMap (WittVector p k) R))).obj ((WittVector.truncatedFunctor p k 0).obj Γ)).right := by
    refine subsingleton_of_forall_eq 0 fun x => ?_
    have h01 : (0 : TruncatedWittVector p 0 Γ) = 1 := TruncatedWittVector.ext (p := p) (·.elim0)
    have g := (pushout.inl ((WittVector.truncatedFunctor p k 0).obj Γ).hom
      (CommRingCat.ofHom (algebraMap (WittVector p k) R))).hom
    have h : (0 : (pushout ((WittVector.truncatedFunctor p k 0).obj Γ).hom
      (CommRingCat.ofHom (algebraMap (WittVector p k) R)) : CommRingCat)) = 1 :=
      (map_zero g).symm.trans ((congrArg g h01).trans (map_one g))
    exact (mul_one x).symm.trans ((congrArg (x * ·) h.symm).trans (mul_zero x))
  refine ⟨isPerfect_spec_of_perfectRing p k, ⟨NatIso.ofComponents (fun Γ => ?_) fun _ => ?_⟩⟩
  · exact (@Equiv.ofUnique _ _ (uniquePointsTerminal _)
      (@uniquePointsOfSubsingleton _ Y _ (hz Γ.obj))).toIso
  · ext x
    exact @Subsingleton.elim _
      (@Unique.instSubsingleton _ (@uniquePointsOfSubsingleton _ Y _ (hz _))) _ _

/-- Non-instance: `∅` is not `𝔊_i` of the terminal scheme: `Spec 𝔽_p` is a perfect test algebra
with a point. Catches `IsPerfectGreenberg` asking only for a morphism of functors, not an iso.
Catalogue: nt-con-the-group-scheme-g-i-y-its-perfection-i-y-and-the-pro-system. -/
theorem not_isPerfectGreenberg_empty (i : ℕ) :
    ¬ IsPerfectGreenberg p (ZMod p) (WittVector p (ZMod p)) i (Over.mk (𝟙 _))
      (Over.mk (Scheme.emptyTo (Spec (.of (ZMod p))))) := by
  rintro ⟨-, ⟨e⟩⟩
  have hΓ : Function.Bijective fun x : ZMod p => x ^ p := by
    simp only [ZMod.pow_card]; exact Function.bijective_id
  have g := e.inv.app ⟨CommAlgCat.of (ZMod p) (ZMod p), ZMod.natCast_self p, ⟨hΓ⟩⟩
    (Over.mkIdTerminal.from _)
  exact isEmptyElim
    (show (∅ : Scheme.{0}) from g.left (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (ZMod p)))

/-- Characterisation: level `0` of `R_i = R/𝔪^{i+1}` is the residue field. Catches `R_i = R/𝔪^i`
(so that `R_0 = 0`). Catalogue: nt-con-greenberg-functor. -/
theorem truncationTower_zero (R : Type u) [CommRing R] [IsLocalRing R] :
    Nonempty (((IsLocalRing.truncationTower R).obj (op 0)).right ≃+*
      IsLocalRing.ResidueField R) :=
  ⟨Ideal.quotEquivOfEq (R := R) (I := IsLocalRing.maximalIdeal R ^ (0 + 1))
    (J := IsLocalRing.maximalIdeal R) (pow_one _)⟩

/-- Characterisation: the kernel of `R → R_n` is `𝔪^{n+1}`. Catches `R_n = R/𝔪^n`.
Catalogue: nt-con-greenberg-functor. -/
theorem truncationTower_ker (R : Type u) [CommRing R] [IsLocalRing R] (n : ℕ) :
    RingHom.ker ((IsLocalRing.truncationTower R).obj (op n)).hom.hom =
      IsLocalRing.maximalIdeal R ^ (n + 1) :=
  Ideal.mk_ker

/-- Degenerate case: the terminal `R`-scheme has exactly one point at every level.
Catalogue: nt-con-greenberg-functor. -/
theorem greenbergSystemEquichar_terminal (k : Type u) [Field k] (R : Type u) [CommRing R]
    [Algebra k R] [IsLocalRing R] (i : ℕ) (Γ : CommAlgCat.{u} k) :
    Nonempty (Unique (((greenbergSystemEquichar k R (Over.mk (𝟙 (Spec (.of R))))).obj
      (op i)).obj Γ)) :=
  ⟨uniquePointsTerminal _⟩

/-- Computed case: `G_i(𝔸¹_R)(Γ) = R_i ⊗_R (R ⊗_k Γ) = R_i ⊗_k Γ`, with `R ⊗_k Γ` the pushout of
rings. Catches the truncation `R_i` dropped (`G(R ⊗_k Γ)` at every level).
Catalogue: nt-con-greenberg-functor. -/
theorem greenbergSystemEquichar_affineLine (k : Type u) [Field k] (R : Type u) [CommRing R]
    [Algebra k R] [IsLocalRing R] (i : ℕ) (Γ : CommAlgCat.{u} k) :
    Nonempty (((greenbergSystemEquichar k R ((algSpec (.of R)).obj
      (op (CommAlgCat.of R (Polynomial R))))).obj (op i)).obj Γ ≃
      (R ⧸ IsLocalRing.maximalIdeal R ^ (i + 1)) ⊗[R] (commAlgCatEquivUnder (.of R)).inverse.obj
        ((Under.pushout (CommRingCat.ofHom (algebraMap k R))).obj
          ((commAlgCatEquivUnder (.of k)).functor.obj Γ))) :=
  ⟨(pointsAffineLineEquiv _).trans (coprodRightEquiv _ _)⟩

/-- The terminal `R`-scheme `Spec R` is the Néron model of the point `Spec K`. -/
noncomputable def NeronModel.terminal (R K : Type u) [CommRing R] [Field K] [Algebra R K]
    [IsFractionRing R K] : NeronModel R K (𝟙 (Spec (.of K))) where
  model := Spec (.of R)
  toBase := 𝟙 _
  smooth := inferInstance
  genericFibreIso := asIso (pullback.snd (𝟙 _) _)
  genericFibreIso_hom_comp := Category.comp_id _
  existsUnique_extension T t _ h hh := by
    refine ⟨t, ⟨Category.comp_id t, ?_⟩, fun g ⟨w, _⟩ ↦ by simpa using w⟩
    rw [← Category.comp_id h, hh]
    simp only [asIso_hom, pullback.lift_snd, Category.comp_id]

/-- Degenerate case: the terminal `R`-scheme is a Néron model of the point `Spec K`, for every
`R` with fraction field `K`. Catches a Néron property that no scheme satisfies.
Catalogue: nt-con-n-ron-model-2. -/
theorem NeronModel.nonempty_terminal (R K : Type u) [CommRing R] [Field K] [Algebra R K]
    [IsFractionRing R K] : Nonempty (NeronModel R K (𝟙 (Spec (.of K)))) :=
  ⟨NeronModel.terminal R K⟩

/-- Non-instance: the empty scheme is not the model of a Néron model of the point: the mapping
property extends `Spec K → Spec K` to `Spec R → 𝕋`, and `Spec R` is nonempty.
Catches the mapping property without its existence half.
Catalogue: nt-con-n-ron-model-2. -/
theorem NeronModel.not_isEmpty_model {R K : Type u} [CommRing R] [Field K] [Algebra R K]
    [IsFractionRing R K] (N : NeronModel R K (𝟙 (Spec (.of K)))) : ¬ IsEmpty N.model := by
  intro hN
  have : Nontrivial R := (IsFractionRing.nontrivial_iff_nontrivial R K).2 inferInstance
  obtain ⟨g, -, -⟩ := N.existsUnique_extension (Spec (.of R)) (𝟙 _) inferInstance
    (pullback.snd _ _) (Category.comp_id _)
  obtain ⟨x⟩ : Nonempty (PrimeSpectrum R) := inferInstance
  exact hN.elim (g.base x)

/-- `G_i(T)(Γ) = 𝕋(R ⊗_{W(k)} W_i(Γ))`, the `R`-morphisms from
`Spec (R ⊗_{W(k)} W_i(Γ))` to the Néron model `𝕋`, as an equivalence. -/
noncomputable def NeronModel.perfectGreenbergSystemEquiv (k : Type u) [CommRing k]
    {R K : Type u} [CommRing R] [Algebra (WittVector p k) R] [Field K] [Algebra R K]
    [IsFractionRing R K] {T : Scheme.{u}} {t : T ⟶ Spec (.of K)} (N : NeronModel R K t) (i : ℕ)
    (Γ : PerfectCommAlgCat p k) :
    ((N.perfectGreenbergSystem p k).obj (op i)).obj Γ ≃
      {g : Spec ((Under.pushout (CommRingCat.ofHom (algebraMap (WittVector p k) R))).obj
          ((WittVector.truncatedFunctor p k i).obj Γ.obj)).right ⟶ N.model //
        g ≫ N.toBase = Spec.map ((Under.pushout (CommRingCat.ofHom
          (algebraMap (WittVector p k) R))).obj
            ((WittVector.truncatedFunctor p k i).obj Γ.obj)).hom} where
  toFun g := ⟨g.left, Over.w g⟩
  invFun g := Over.homMk g.1 g.2
  left_inv _ := rfl
  right_inv _ := rfl

/-- Characterisation: `G_i(T)(Γ) = 𝕋(R ⊗_{W(k)} W_i(Γ))`, the `R`-morphisms from
`Spec (R ⊗_{W(k)} W_i(Γ))` to the Néron model `𝕋`, at every level `i` and perfect `Γ`. Catches
`G(T)` built from another `R`-scheme (e.g. the terminal one) than the Néron model.
Catalogue: nt-con-n-ron-model-2. -/
theorem NeronModel.nonempty_perfectGreenbergSystem_equiv (k : Type u) [CommRing k]
    {R K : Type u} [CommRing R] [Algebra (WittVector p k) R] [Field K] [Algebra R K]
    [IsFractionRing R K] {T : Scheme.{u}} {t : T ⟶ Spec (.of K)} (N : NeronModel R K t) (i : ℕ)
    (Γ : PerfectCommAlgCat p k) :
    Nonempty (((N.perfectGreenbergSystem p k).obj (op i)).obj Γ ≃
      {g : Spec ((Under.pushout (CommRingCat.ofHom (algebraMap (WittVector p k) R))).obj
          ((WittVector.truncatedFunctor p k i).obj Γ.obj)).right ⟶ N.model //
        g ≫ N.toBase = Spec.map ((Under.pushout (CommRingCat.ofHom
          (algebraMap (WittVector p k) R))).obj
            ((WittVector.truncatedFunctor p k i).obj Γ.obj)).hom}) :=
  ⟨{ toFun g := ⟨g.left, Over.w g⟩
     invFun g := Over.homMk g.1 g.2
     left_inv _ := rfl
     right_inv _ := rfl }⟩

/-- Degenerate case: for the Néron model `Spec R` of the point `Spec K`, every level of `G(T)`
has exactly one point at every perfect `Γ`. Catches `G(T)` built from a scheme other than `𝕋`
(e.g. the generic fibre `Spec K`, which has no `R ⊗_{W(k)} W_i(Γ)`-point when `R ≠ K`).
Catalogue: nt-con-n-ron-model-2. -/
theorem NeronModel.perfectGreenbergSystem_terminal (k : Type u) [CommRing k] (R K : Type u)
    [CommRing R] [Algebra (WittVector p k) R] [Field K] [Algebra R K] [IsFractionRing R K]
    (i : ℕ) (Γ : PerfectCommAlgCat p k) :
    Nonempty (Unique ((((NeronModel.terminal R K).perfectGreenbergSystem p k).obj (op i)).obj Γ)) :=
  ⟨uniquePointsTerminal _⟩

/-- Characterisation: for `R' = R²` the norm of `u ∈ Aˣ ⊆ (A ⊗_R R')ˣ` is `u^[R' : R] = u²`.
Catches an inverted norm or the trivial homomorphism.
Catalogue: nt-con-the-groups-u-k-v-k-v-k-and-their-exact-sequence. -/
theorem normUnits_algebraMap (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] (u : Aˣ) :
    (normUnits R (Fin 2 → R) A
      (Units.map (algebraMap A (A ⊗[R] (Fin 2 → R))).toMonoidHom u) : A) = u ^ 2 := by
  simpa [normUnits] using
    Algebra.norm_algebraMap_of_basis ((Pi.basisFun R (Fin 2)).baseChange A) (u : A)

/-- Characterisation: for `R' = R²`, `u ∈ U_K(Γ)_i` lies in `V_{K'}(Γ)_i` iff `u² = 1`. Catches a
carrier that is not the kernel of the norm (e.g. all of `U_{K'}`).
Catalogue: nt-con-the-groups-u-k-v-k-v-k-and-their-exact-sequence. -/
theorem algebraMap_mem_greenbergNormKernel_iff (k : Type u) [CommRing k] (R : Type u)
    [CommRing R] [Algebra (WittVector p k) R] (i : ℕ) (Γ : CommAlgCat.{u} k)
    (u : ((commAlgCatEquivUnder (.of R)).inverse.obj ((Under.pushout (CommRingCat.ofHom
      (algebraMap (WittVector p k) R))).obj ((WittVector.truncatedFunctor p k i).obj Γ)))ˣ) :
    Units.map (algebraMap _ (_ ⊗[R] (Fin 2 → R))).toMonoidHom u ∈
      greenbergNormKernel p k R (Fin 2 → R) i Γ ↔ u ^ 2 = 1 := by
  rw [greenbergNormKernel, MonoidHom.mem_ker, ← Units.val_inj, normUnits_algebraMap,
    Units.val_one, ← Units.val_pow_eq_pow_val, Units.val_eq_one]

/-- Characterisation: the norm `U_{K'} → U_K` of `R' = R²` sends `u ∈ U_K(Γ)_i` to `u²`, at every
level and perfect `Γ`. Catches an inverted or trivial norm transformation.
Catalogue: nt-con-the-groups-u-k-v-k-v-k-and-their-exact-sequence. -/
theorem greenbergNorm_algebraMap (k : Type u) [CommRing k] (R : Type u) [CommRing R]
    [Algebra (WittVector p k) R] (i : ℕ) (Γ : PerfectCommAlgCat p k)
    (u : ((commAlgCatEquivUnder (.of R)).inverse.obj ((Under.pushout (CommRingCat.ofHom
      (algebraMap (WittVector p k) R))).obj ((WittVector.truncatedFunctor p k i).obj Γ.obj)))ˣ) :
    (((greenbergNorm p k R (Fin 2 → R)).app (op i)).app Γ).hom (Units.map (algebraMap
      ((commAlgCatEquivUnder (.of R)).inverse.obj ((Under.pushout (CommRingCat.ofHom
        (algebraMap (WittVector p k) R))).obj ((WittVector.truncatedFunctor p k i).obj Γ.obj)))
      (((commAlgCatEquivUnder (.of R)).inverse.obj ((Under.pushout (CommRingCat.ofHom
        (algebraMap (WittVector p k) R))).obj ((WittVector.truncatedFunctor p k i).obj Γ.obj)))
          ⊗[R] (Fin 2 → R))).toMonoidHom u) = u ^ 2 :=
  Units.ext (by exact normUnits_algebraMap R _ u)

/-- Characterisation: `u ∈ U_K(Γ)_i` lies in the subfunctor `V_{K'} ⊆ U_{K'}` (`R' = R²`) iff
`u² = 1`. Catches `V_{K'}` taken as all of `U_{K'}` or its inclusion not the subtype.
Catalogue: nt-con-the-groups-u-k-v-k-v-k-and-their-exact-sequence. -/
theorem algebraMap_mem_range_greenbergNormKerι_iff (k : Type u) [CommRing k] (R : Type u)
    [CommRing R] [Algebra (WittVector p k) R] (i : ℕ) (Γ : PerfectCommAlgCat p k)
    (u : ((commAlgCatEquivUnder (.of R)).inverse.obj ((Under.pushout (CommRingCat.ofHom
      (algebraMap (WittVector p k) R))).obj ((WittVector.truncatedFunctor p k i).obj Γ.obj)))ˣ) :
    Units.map (algebraMap
      ((commAlgCatEquivUnder (.of R)).inverse.obj ((Under.pushout (CommRingCat.ofHom
        (algebraMap (WittVector p k) R))).obj ((WittVector.truncatedFunctor p k i).obj Γ.obj)))
      (((commAlgCatEquivUnder (.of R)).inverse.obj ((Under.pushout (CommRingCat.ofHom
        (algebraMap (WittVector p k) R))).obj ((WittVector.truncatedFunctor p k i).obj Γ.obj)))
          ⊗[R] (Fin 2 → R))).toMonoidHom u ∈
      Set.range (((greenbergNormKerι p k R (Fin 2 → R)).app (op i)).app Γ).hom ↔ u ^ 2 = 1 := by
  rw [← algebraMap_mem_greenbergNormKernel_iff p k R i Γ.obj u]
  constructor
  · rintro ⟨x, hx⟩
    exact hx ▸ x.2
  · exact fun h => ⟨⟨_, h⟩, rfl⟩

/-- Degenerate case: for the trivial extension `R' = R` the norm `N_{R/R}` is the identity, so
`V_{K'}(Γ)_i` is trivial at every level and every `Γ`. Catches a kernel that is not of the norm
(e.g. all of `U_{K'}`) and a norm that is not the determinant of multiplication.
Catalogue: nt-con-the-groups-u-k-v-k-v-k-and-their-exact-sequence. -/
theorem greenbergNormKernel_self (k : Type u) [CommRing k] (R : Type u) [CommRing R]
    [Algebra (WittVector p k) R] (i : ℕ) (Γ : CommAlgCat.{u} k) :
    greenbergNormKernel p k R R i Γ = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun u hu => ?_
  rw [greenbergNormKernel, MonoidHom.mem_ker, normUnits, ← Units.val_inj, Units.coe_map,
    Units.val_one, ← Algebra.norm_eq_of_algEquiv (Algebra.TensorProduct.rid R _ _),
    Algebra.norm_self, MonoidHom.id_apply] at hu
  exact Units.ext ((Algebra.TensorProduct.rid R _ _).injective (hu.trans (map_one _).symm))

/-- Degenerate case: an étale group is pro-étale (the one-object diagram). Catches ⸢pro-étale⸣
strengthened to pro-(quasi-compact étale), i.e. profinite.
Catalogue: nt-con-maximal-tale-quotient-functor-0-and-its-left-derived-functor. -/
theorem isProEtale_of_etale (k : Type u) [CommRing k] (E : CommGrp (Over (Spec (.of k))))
    (h : Etale E.X.hom) : GroupScheme.IsProEtale k E :=
  ⟨Discrete PUnit, inferInstance, inferInstance, (Functor.const _).obj E, 𝟙 _, fun _ => h,
    ⟨{ lift := fun s => s.π.app ⟨⟨⟩⟩
       fac := fun s j => by obtain ⟨⟨⟩⟩ := j; simp; exact Category.comp_id _
       uniq := fun s m hm => by
         have h' := hm ⟨⟨⟩⟩
         simp at h'
         exact (Category.comp_id m).symm.trans h' }⟩⟩

/-- Characterisation: the maximal étale quotient is unique up to isomorphism. Catches the
universal property without uniqueness of the factorisation.
Catalogue: nt-con-maximal-tale-quotient-functor-0-and-its-left-derived-functor. -/
theorem isMaximalEtaleQuotient_unique (k : Type u) [CommRing k]
    {G E E' : CommGrp (Over (Spec (.of k)))} {q : G ⟶ E} {q' : G ⟶ E'}
    (hq : GroupScheme.IsMaximalEtaleQuotient k q) (hq' : GroupScheme.IsMaximalEtaleQuotient k q') :
    Nonempty (E ≅ E') := by
  obtain ⟨f, hf⟩ := (hq.2 E' hq'.1).2 q'
  obtain ⟨g, hg⟩ := (hq'.2 E hq.1).2 q
  have hf : q ≫ f = q' := hf
  have hg : q' ≫ g = q := hg
  refine ⟨⟨f, g, (hq.2 E hq.1).1 ?_, (hq'.2 E' hq'.1).1 ?_⟩⟩
  · show q ≫ f ≫ g = q ≫ 𝟙 E
    rw [reassoc_of% hf, hg, Category.comp_id]
  · show q' ≫ g ≫ f = q' ≫ 𝟙 E'
    rw [reassoc_of% hg, hf, Category.comp_id]

/-- Degenerate case: a pro-étale group is its own maximal étale quotient.
Catalogue: nt-con-maximal-tale-quotient-functor-0-and-its-left-derived-functor. -/
theorem isMaximalEtaleQuotient_id (k : Type u) [CommRing k] {G : CommGrp (Over (Spec (.of k)))}
    (hG : GroupScheme.IsProEtale k G) : GroupScheme.IsMaximalEtaleQuotient k (𝟙 G) :=
  ⟨hG, fun _ _ => by simp only [Category.id_comp]; exact Function.bijective_id⟩

/-- `Spec k → Spec k[ε]` (reduction `ε ↦ 0`) has square-zero kernel. -/
lemma isNilpotent_ker_specMap_dualNumberFst (k : Type u) [Field k] :
    IsNilpotent (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom :
      CommRingCat.of (DualNumber k) ⟶ .of k)).ker := by
  refine ⟨2, le_bot_iff.mp (Scheme.IdealSheafData.le_of_isAffine ?_)⟩
  rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, pow_two, Scheme.IdealSheafData.ideal_bot,
    Pi.bot_apply, Ideal.mul_le]
  intro r hr s hs
  have key : ∀ x ∈ RingHom.ker (Spec.map (CommRingCat.ofHom
      (TrivSqZeroExt.fstHom k k k).toRingHom : CommRingCat.of (DualNumber k) ⟶ .of k)).appTop.hom,
      ((Scheme.ΓSpecIso (.of (DualNumber k))).hom x).fst = 0 := by
    intro x hx
    have := congr((Scheme.ΓSpecIso (.of k)).hom.hom $(RingHom.mem_ker.mp hx))
    rw [← CommRingCat.comp_apply, Scheme.ΓSpecIso_naturality, map_zero] at this
    exact this
  have hr' := key r (Scheme.Hom.ideal_ker_le _ _ hr)
  have hs' := key s (Scheme.Hom.ideal_ker_le _ _ hs)
  refine (Scheme.ΓSpecIso (.of (DualNumber k))).commRingCatIsoToRingEquiv.injective ?_
  change (Scheme.ΓSpecIso _).hom (r * s) = (Scheme.ΓSpecIso _).hom 0
  rw [map_mul, map_zero]
  ext <;> simp [hr', hs']

/-- Excluded case: `𝔾_a` over a field is not pro-étale. The maps `Spec k[ε] → 𝔾_a`, `t ↦ 0` and
`t ↦ ε`, agree on `Spec k`; an étale `D_i` is formally unramified, so their composites with every
cone leg agree, and the limit property makes them equal. Catches `IsProEtale` without the étale
condition on the diagram (then every group is pro-étale).
Catalogue: nt-con-maximal-tale-quotient-functor-0-and-its-left-derived-functor. -/
theorem not_isProEtale_Ga (k : Type u) [Field k] :
    ¬ GroupScheme.IsProEtale k (GroupScheme.Ga k) := by
  rintro ⟨I, _, _, D, π, hD, ⟨hl⟩⟩
  let T : Over (Spec (.of k)) :=
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))))
  let g (φ : SymmetricAlgebra k k →ₐ[k] DualNumber k) : T ⟶ (GroupScheme.Ga k).X :=
    Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom)) (by
      change Spec.map _ ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x => φ.commutes x)))
  let φ₀ := SymmetricAlgebra.lift (0 : k →ₗ[k] DualNumber k)
  let φ₁ := SymmetricAlgebra.lift (LinearMap.toSpanSingleton k (DualNumber k) DualNumber.eps)
  have hfst : (TrivSqZeroExt.fstHom k k k).comp φ₀ = (TrivSqZeroExt.fstHom k k k).comp φ₁ :=
    SymmetricAlgebra.algHom_ext (LinearMap.ext fun x => by simp [φ₀, φ₁])
  have hi := IsClosedImmersion.spec_of_surjective
    (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom :
      CommRingCat.of (DualNumber k) ⟶ .of k) fun x => ⟨TrivSqZeroExt.inl x, rfl⟩
  have hleg (Y : Over (Spec (.of k))) [Etale Y.hom] (ψ : (GroupScheme.Ga k).X ⟶ Y) :
      g φ₀ ≫ ψ = g φ₁ ≫ ψ := by
    apply Over.OverMorphism.ext
    rw [Over.comp_left, Over.comp_left]
    refine FormallyUnramified.hom_ext
      (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom))
      (isNilpotent_ker_specMap_dualNumberFst k) Y.hom ?_ ?_
    · rw [← Category.assoc, ← Category.assoc]
      congr 1
      change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
      rw [← Spec.map_comp, ← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext congr(AlgHom.toRingHom $hfst))
    · simp only [Category.assoc, Over.w]
  have key : g φ₀ = g φ₁ := hl.hom_ext fun j => by
    have := hD j
    exact hleg (D.obj j).X ((CommGrp.forget _).map (π.app j))
  have h := congr(((CommRingCat.Hom.hom ($(Spec.map_injective congr(($key).left))))
    (SymmetricAlgebra.ι k k 1)).snd)
  simp [φ₀, φ₁] at h

section Equichar

variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R] [IsLocalRing R]
  (F : Sheaf (Scheme.fppfTopology.over (Spec (.of R))) AddCommGrpCat.{u + 1})

/-- Characterisation in degree `0`: `R^0 α̂_* F = lim_i` of the sheafified `S' ↦ F(X_i ×_k S')`.
Catches a degree shift (`H^{r+1}` for `H^r`).
Catalogue: nt-con-the-functor-r-r-and-its-identification-with-the-greenberg-co. -/
theorem completedHigherDirectImage_zero :
    Nonempty (completedHigherDirectImage p R F 0 ≅
      limit (((((IsLocalRing.truncationTower R).rightOp ⋙
          (commAlgCatEquivUnder (.of R)).inverse.op ⋙ algSpec (.of R)) ⋙ prod.functor ⋙
            (Functor.whiskeringLeft _ _ _).obj (ObjectProperty.ι (Scheme.IsPerfectAlgebraic p k) ⋙
              Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k R))))).op ⋙
        Functor.opHom _ _ ⋙ (Functor.whiskeringRight _ _ _).obj F.obj) ⋙ presheafToSheaf _ _)) :=
  ⟨HasLimit.isoOfNatIso (Functor.isoWhiskerRight (Functor.isoWhiskerLeft _
    (Functor.isoWhiskerLeft _ ((Functor.whiskeringRight _ _ _).mapIso
      ((sheafToPresheaf _ _).rightDerivedZeroIsoSelf.app F)))) _)⟩

/-- Degenerate case: an injective `F` has `R^{r+1} α̂_* F = 0`. Catches `H^r` replaced by a functor
that is not effaceable (e.g. the sections in every degree).
Catalogue: nt-con-the-functor-r-r-and-its-identification-with-the-greenberg-co. -/
theorem isZero_completedHigherDirectImage_succ [Injective F] (r : ℕ) :
    IsZero (completedHigherDirectImage (k := k) p R F (r + 1)) :=
  isZero_limit_of_isZero _ fun _ => Functor.map_isZero (presheafToSheaf _ _)
    (Functor.map_isZero ((Functor.whiskeringLeft _ _ _).obj _)
      (Functor.isZero_rightDerived_obj_injective_succ _ r F))

end Equichar

section Curve

variable {k : Type u} [Field k] {U : Scheme.{u}} (π : U ⟶ Spec (.of k))

section

variable (N : Sheaf (Scheme.fppfTopology.over U) AddCommGrpCat.{u + 1})

/-- Characterisation in degree `0`: `R^0 π_* N` is the sheafified `S' ↦ N(U_{S'})`. Catches a
degree shift (`H^{r+1}` for `H^r`).
Catalogue: nt-con-sheaves-r-r-n-and-r-r-n-on-the-perfect-site-of-s-for-a-finit. -/
theorem higherDirectImagePerfect_zero :
    Nonempty (higherDirectImagePerfect p π N 0 ≅ (presheafToSheaf _ _).obj
      ((ObjectProperty.ι (Scheme.IsPerfectAlgebraic p k) ⋙ Over.pullback π).op ⋙ N.obj)) :=
  ⟨(presheafToSheaf _ _).mapIso (Functor.isoWhiskerLeft _
    ((sheafToPresheaf _ _).rightDerivedZeroIsoSelf.app N))⟩

/-- Degenerate case: an injective `N` has `R^{r+1} π_* N = 0`.
Catalogue: nt-con-sheaves-r-r-n-and-r-r-n-on-the-perfect-site-of-s-for-a-finit. -/
theorem isZero_higherDirectImagePerfect_succ [Injective N] (r : ℕ) :
    IsZero (higherDirectImagePerfect p π N (r + 1)) :=
  Functor.map_isZero (presheafToSheaf _ _)
    (Functor.map_isZero ((Functor.whiskeringLeft _ _ _).obj _)
      (Functor.isZero_rightDerived_obj_injective_succ _ r N))

end

variable {N : Sheaf (Scheme.fppfTopology.over U) AddCommGrpCat.{u + 1}} (I : InjectiveResolution N)
  {Z : PerfectSite p k ⥤ Over U}
  (i : Z ⟶ ObjectProperty.ι (Scheme.IsPerfectAlgebraic p k) ⋙ Over.pullback π)

/-- Agreement: the cone at `S'`, shifted by `-1`, is Canon's `Sheaf.compactSupportComplex`
of `I` along `Z''_{S'} → U_{S'}`.
Catalogue: nt-con-sheaves-r-r-n-and-r-r-n-on-the-perfect-site-of-s-for-a-finit. -/
theorem compactSupportConePresheaf_shift (S : (PerfectSite p k)ᵒᵖ) :
    Nonempty (((compactSupportConePresheaf p π I i).obj S)⟦(-1 : ℤ)⟧ ≅
      Sheaf.compactSupportComplex I (i.app S.unop)) :=
  ⟨Iso.refl _⟩

/-- Degenerate case: `R^r π_! N = 0` for `r < 0`. Catches the shift by `-1` of the cone dropped
(then degree `-1` is `ker(Γ(U, I^0) → Γ(U, I^1) ⊕ Γ(Z, I^0))`).
Catalogue: nt-con-sheaves-r-r-n-and-r-r-n-on-the-perfect-site-of-s-for-a-finit. -/
theorem isZero_compactSupportDirectImagePerfect_of_neg (r : ℤ) (hr : r < 0) :
    IsZero (compactSupportDirectImagePerfect p π I i r) :=
  Functor.map_isZero _ (Functor.isZero _ fun _ =>
    Sheaf.compactSupportCohomology_isZero_of_neg I _ r hr)

end Curve

end AlgebraicGeometry

namespace ComplementaryLemmas

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry

variable (p : ℕ) [Fact p.Prime]

section Curve

variable {k : Type u} [Field k] {U : Scheme.{u}} (π : U ⟶ Spec (.of k))
  (N : Sheaf (Scheme.fppfTopology.over U) AddCommGrpCat.{u + 1})

/-- `R^r π_* N` is computed by any injective resolution `N → I^•`: it is the sheaf of
`S' ↦ H^r(Γ(U_{S'}, I^•))`. -/
theorem nonempty_higherDirectImagePerfect_iso (I : InjectiveResolution N) (r : ℕ) :
    Nonempty (higherDirectImagePerfect p π N r ≅ (presheafToSheaf _ _).obj
      ((ObjectProperty.ι (Scheme.IsPerfectAlgebraic p k) ⋙ Over.pullback π).op ⋙
        (((sheafToPresheaf _ _).mapHomologicalComplex _).obj I.cocomplex).homology r)) :=
  ⟨(presheafToSheaf _ _).mapIso (Functor.isoWhiskerLeft _ (I.isoRightDerivedObj _ r))⟩

/-- Over an algebraically closed field `k` the sections of `R^r π_* N` over `Spec k` are
`H^r(U, N)`. -/
theorem nonempty_higherDirectImagePerfect_obj_iso [IsAlgClosed k] [CharP k p] (r : ℕ) :
    Nonempty ((higherDirectImagePerfect p π N r).obj.obj (op (perfectPoint p k)) ≅
      (((sheafToPresheaf _ _).rightDerived r).obj N).obj (op (Over.mk (𝟙 U)))) := by
  have e : (Over.pullback π).obj (Over.mk (𝟙 _)) ≅ Over.mk (𝟙 U) :=
    Over.isoMk (asIso (pullback.snd (𝟙 _) π))
  exact ⟨((evaluationIsoSheafify _ _ fun _ hS => perfectPoint_mem p hS (𝟙 _)).app _).symm ≪≫
    (((sheafToPresheaf _ _).rightDerived r).obj N).mapIso e.symm.op⟩

/-- Over an algebraically closed field `k` the sections of `R^r π_! N` over `Spec k` are
`H^r_c(U_k, N)`, where `U_k` is the fibre of `U` over `Spec k`. -/
theorem nonempty_compactSupportDirectImagePerfect_obj_iso [IsAlgClosed k] [CharP k p] {N}
    (I : InjectiveResolution N) {Z : PerfectSite p k ⥤ Over U}
    (i : Z ⟶ ObjectProperty.ι (Scheme.IsPerfectAlgebraic p k) ⋙ Over.pullback π) (r : ℤ) :
    Nonempty ((compactSupportDirectImagePerfect p π I i r).obj.obj (op (perfectPoint p k)) ≅
      Sheaf.compactSupportCohomology I (i.app (perfectPoint p k)) r) :=
  ⟨((evaluationIsoSheafify _ _ fun _ hS => perfectPoint_mem p hS (𝟙 _)).app _).symm⟩

/-- `π_* (ℤ/p)` is not zero for a nonempty scheme over an algebraically closed field. -/
theorem not_isZero_higherDirectImagePerfect_zero [IsAlgClosed k] [CharP k p] [Nonempty U] :
    ¬ IsZero (higherDirectImagePerfect p π (constantFlatSheaf p U) 0) := fun h => by
  obtain ⟨e⟩ := nonempty_higherDirectImagePerfect_obj_iso p π (constantFlatSheaf p U) 0
  have h0 := (Functor.map_isZero
    (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op (perfectPoint p k))) h).of_iso
    ((((sheafToPresheaf _ _).rightDerivedZeroIsoSelf.app _).app _).symm ≪≫ e.symm)
  have : Nonempty (Over.mk (𝟙 U)).left := ‹_›
  exact constantFlatSheaf_map_ne_zero p (Over.mk (𝟙 U)) (h0.eq_of_src _ _)

/-- `R^1 π_* (ℤ/p)` is not zero for the affine line `π : 𝔸¹ → Spec k` over an algebraically closed
field: `y^p - y = x` defines a connected étale covering of the line. -/
theorem not_isZero_higherDirectImagePerfect_one [IsAlgClosed k] [CharP k p] :
    ¬ IsZero (higherDirectImagePerfect p
      (Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k)))) (constantFlatSheaf p _) 1) :=
  fun h => by
  obtain ⟨e⟩ := nonempty_higherDirectImagePerfect_obj_iso p
    (Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k)))) (constantFlatSheaf p _) 1
  exact ArtinSchreierClass.not_isZero_affineLine k p (Iso.refl (constantFlatSheaf p _).obj)
    ((Functor.map_isZero (sheafToPresheaf _ _ ⋙
      (evaluation _ _).obj (op (perfectPoint p k))) h).of_iso e.symm)

end Curve

section Equichar

attribute [local instance] Over.ConstructProducts.over_binaryProduct_of_pullback

variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R] [IsLocalRing R]
  (F : Sheaf (Scheme.fppfTopology.over (Spec (.of R))) AddCommGrpCat.{u + 1})

/-- Over an algebraically closed field `k` the sections of `R^r α̂_* F` over `Spec k` are
`lim_i H^r(X_i, F)`. -/
theorem nonempty_completedHigherDirectImage_obj_iso [IsAlgClosed k] [CharP k p] (r : ℕ) :
    Nonempty ((completedHigherDirectImage p R F r).obj.obj (op (perfectPoint p k)) ≅
      limit (((IsLocalRing.truncationTower R).rightOp ⋙ (commAlgCatEquivUnder (.of R)).inverse.op ⋙
        algSpec (.of R)).op ⋙ ((sheafToPresheaf _ _).rightDerived r).obj F)) :=
  have hd : IsTerminal ((ObjectProperty.ι (Scheme.IsPerfectAlgebraic p k) ⋙
      Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k R)))).obj (perfectPoint p k)) :=
    IsTerminal.isTerminalObj (Over.pullback _) _ Over.mkIdTerminal
  ⟨limitSheafifyIso _ _ (fun _ hS => perfectPoint_mem p hS (𝟙 _)) _ ≪≫
    HasLimit.isoOfNatIso (compIsoEvaluation _ _ hd _).symm⟩

/-- `α̂_* (ℤ/p)` is not zero. -/
theorem not_isZero_completedHigherDirectImage_zero [IsAlgClosed k] [CharP k p] :
    ¬ IsZero (completedHigherDirectImage (k := k) p R (constantFlatSheaf p _) 0) := fun h => by
  obtain ⟨e⟩ := nonempty_completedHigherDirectImage_obj_iso (k := k) p R (constantFlatSheaf p _) 0
  have h0 := (Functor.map_isZero
    (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op (perfectPoint p k))) h).of_iso
    (HasLimit.isoOfNatIso (Functor.isoWhiskerLeft _
      (((sheafToPresheaf _ _).rightDerivedZeroIsoSelf.app _))).symm ≪≫ e.symm)
  have : Nontrivial (R ⧸ IsLocalRing.maximalIdeal R ^ (0 + 1)) :=
    Ideal.Quotient.nontrivial_iff.2 (by
      rw [zero_add, pow_one]
      exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top)
  have : Nonempty (PrimeSpectrum (R ⧸ IsLocalRing.maximalIdeal R ^ (0 + 1))) := inferInstance
  exact not_isZero_limit_of_map_ne_zero 0 (@constantFlatSheaf_map_ne_zero p _ _ _ this) h0

end Equichar

end ComplementaryLemmas
