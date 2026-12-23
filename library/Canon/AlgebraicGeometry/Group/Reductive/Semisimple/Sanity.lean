import Canon.AlgebraicGeometry.Group.Reductive.Semisimple
import Canon.AlgebraicGeometry.Group.Linear.Torus.Sanity
import Canon.AlgebraicGeometry.Group.Reductive.SimplyConnectedCover.Sanity
import Canon.Lemmas.LinearAlgebraicGroup.MuP
import Canon.Lemmas.LinearAlgebraicGroup.TrivialGroupScheme
import Canon.Lemmas.AlgebraicGroup.DerivedSeries
import Canon.Lemmas.AlgebraicGroup.SL2
import Canon.Lemmas.AlgebraicGroup.SL2SimplyConnected
import Canon.AlgebraicGeometry.Shimura.ConnectedDatum.Sanity
import Canon.Models.AdditiveGroupHopf

universe u

open CategoryTheory
open AlgebraicGeometry.AffineGroupScheme.Example
  AlgebraicGeometry.AffineGroupScheme.ReductiveExample
  AlgebraicGeometry.AffineGroupScheme.TorusExample

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme.SemisimpleExample

variable (K : Type u) [Field K]

local notation "K̄" => CommAlgCat.of K (AlgebraicClosure K)

/-- Degenerate case: the trivial group is semisimple, over every field.
Catalogue: nt-def-semisimple-algebraic-group. -/
theorem isSemisimple_trivialGroup : AlgebraicGroup.IsSemisimple (trivialGroup K) :=
  ⟨isSmooth_trivialGroup K, fun N _ R => by
    have : Subsingleton ((restrictBase (AlgebraicClosure K) (trivialGroup K)).obj R) :=
      inferInstanceAs (Subsingleton PUnit)
    exact Subgroup.eq_bot_of_subsingleton (H := _)⟩

/-- Test (`GL_n` is not semisimple), `n = 1`: `𝔾_m` is not semisimple, since `𝔾_{m,K̄}` is a
nontrivial smooth connected commutative (so solvable) normal subgroup of `(𝔾_m)_K̄`.
Catalogue: nt-def-semisimple-algebraic-group. -/
theorem not_isSemisimple_multiplicativeGroup :
    ¬ AlgebraicGroup.IsSemisimple (multiplicativeGroup K) := by
  rintro ⟨-, h⟩
  have hbot := h (gmBaseChangeSubgroup K) (isSolvable_of_comm (isSmooth_multiplicativeGroup _)
    fun R a b => @mul_comm (R : Type u)ˣ _ a b)
    (.of (AlgebraicClosure K) (AlgebraicClosure K))
  obtain ⟨x, hx⟩ := exists_units_ne_one (AlgebraicClosure K)
  have hmem := (MonoidHom.mem_range (f := ((gmBaseChangeSubgroup K).ι.app
    (.of (AlgebraicClosure K) (AlgebraicClosure K))).hom)).mpr ⟨x, rfl⟩
  rw [hbot] at hmem
  exact hx (Subgroup.mem_bot.mp hmem)

/-- In a semisimple `G`, every smooth connected normal subgroup of `G_K̄` with commutative points
is trivial (`R(G_K̄) = 1` excludes every commutative candidate, not only some).
Catalogue: nt-def-semisimple-algebraic-group. -/
theorem range_eq_bot_of_isSemisimple_of_comm {G : CommAlgCat.{u} K ⥤ GrpCat.{u}}
    [(G ⋙ forget GrpCat).IsCorepresentable] (hG : AlgebraicGroup.IsSemisimple G)
    (N : SmoothConnectedNormalSubgroup (restrictBase (AlgebraicClosure K) G))
    (hc : ∀ (R : CommAlgCat.{u} (AlgebraicClosure K)) (a b : N.group.obj R), a * b = b * a)
    (R : CommAlgCat.{u} (AlgebraicClosure K)) : (N.ι.app R).hom.range = ⊥ :=
  hG.2 N (isSolvable_of_comm N.isSmooth hc) R

/-- Degenerate case: the trivial group is pseudo-semisimple, over every field.
Catalogue: nt-def-pseudo-semisimple-group. -/
theorem isPseudoSemisimple_trivialGroup : AlgebraicGroup.IsPseudoSemisimple (trivialGroup K) := by
  have : ∀ R, Subsingleton ((trivialGroup K).obj R) := fun _ => inferInstanceAs (Subsingleton PUnit)
  exact ⟨isSmooth_trivialGroup K, isConnected_trivialGroup K,
    fun N _ R => Subgroup.eq_bot_of_subsingleton (H := _),
    (Subgroup.eq_bot_of_subsingleton (H := _)).trans
      (Subgroup.eq_bot_of_subsingleton (H := _)).symm⟩

/-- Non-instance: `𝔾_m` is not pseudo-semisimple: it is its own nontrivial solvable radical.
Catalogue: nt-def-pseudo-semisimple-group. -/
theorem not_isPseudoSemisimple_multiplicativeGroup :
    ¬ AlgebraicGroup.IsPseudoSemisimple (multiplicativeGroup K) := by
  rintro ⟨hs, hc, h, -⟩
  have hbot := h (selfSubgroup K _ hs hc)
    (isSolvable_of_comm hs fun R a b => @mul_comm (R : Type u)ˣ _ a b) K̄
  obtain ⟨x, hx⟩ := exists_units_ne_one (AlgebraicClosure K)
  have hmem := (MonoidHom.mem_range (f := ((selfSubgroup K _ hs hc).ι.app K̄).hom)).mpr ⟨x, rfl⟩
  rw [hbot] at hmem
  exact hx (Subgroup.mem_bot.mp hmem)

/-- In a pseudo-semisimple `G`, every smooth connected normal `K`-subgroup with commutative
points is trivial.
Catalogue: nt-def-pseudo-semisimple-group. -/
theorem range_eq_bot_of_isPseudoSemisimple_of_comm {G : CommAlgCat.{u} K ⥤ GrpCat.{u}}
    [(G ⋙ forget GrpCat).IsCorepresentable] (hG : AlgebraicGroup.IsPseudoSemisimple G)
    (N : SmoothConnectedNormalSubgroup G)
    (hc : ∀ (R : CommAlgCat.{u} K) (a b : N.group.obj R), a * b = b * a)
    (R : CommAlgCat.{u} K) : (N.ι.app R).hom.range = ⊥ :=
  hG.2.2.1 N (isSolvable_of_comm N.isSmooth hc) R

/-- Degenerate case: the trivial group is simply connected, over every field: a central cover
`G' → 1` by a smooth `G'` has finitely many `K̄`-points, so `O(G')` is reduced of dimension `0`,
connected, with a `K`-point: `O(G') = K`.
Catalogue: nt-def-simply-connected-semisimple-algebraic-group. -/
theorem isSimplyConnected_trivialGroup : AlgebraicGroup.IsSimplyConnected (trivialGroup K) := by
  refine ⟨isSemisimple_trivialGroup K, isConnected_trivialGroup K,
    fun G' _ φ hs hc hφ => ?_⟩
  let A := AlgebraicGeometry.FunctorOfPoints.ringOfFunctions
    (C := CommAlgCat.{u} K) (G' ⋙ forget GrpCat)
  let E := (G' ⋙ forget GrpCat).corepresentableBy
  have : Algebra.FiniteType K A := hs.1
  have : _root_.IsReduced A := isReduced_of_isSmooth K G' hs
  have : PreconnectedSpace (PrimeSpectrum A) := hc.toPreconnectedSpace
  have : Finite ((G' ⋙ forget GrpCat).obj K̄) := by
    have := hφ.2.1
    exact Finite.of_surjective (fun x : (φ.app K̄).hom.ker => x.1) fun y => ⟨⟨y, rfl⟩, rfl⟩
  have : Finite (A →ₐ[K] AlgebraicClosure K) :=
    Finite.of_injective (fun f => E.homEquiv (CommAlgCat.ofHom f)) fun f g h =>
      congrArg CommAlgCat.Hom.hom (E.homEquiv.injective h)
  let e : A →ₐ[K] K := (E.homEquiv.symm (1 : G'.obj (CommAlgCat.of K K))).hom
  have key : ∀ R (f g : A ⟶ R), f = g := fun R f g => CommAlgCat.hom_ext <| AlgHom.ext fun a => by
    rw [SimplyConnectedCoverExample.eq_algebraMap_of_finite_algHom K e a, f.hom.commutes,
      g.hom.commutes]
  have hsub : ∀ R, Subsingleton (G'.obj R) := fun R =>
    ⟨fun x y => E.homEquiv.symm.injective (key _ _ _)⟩
  have : ∀ R, IsIso (φ.app R) := fun R => by
    have : IsIso ((forget GrpCat).map (φ.app R)) := (isIso_iff_bijective _).mpr
      ⟨fun x y _ => (hsub R).elim x y, fun _ => ⟨1, rfl⟩⟩
    exact isIso_of_reflects_iso _ (forget GrpCat)
  exact NatIso.isIso_of_isIso_app φ

/-- Non-instance: `𝔾_m` is not simply connected (it is not semisimple).
Catalogue: nt-def-simply-connected-semisimple-algebraic-group. -/
theorem not_isSimplyConnected_multiplicativeGroup :
    ¬ AlgebraicGroup.IsSimplyConnected (multiplicativeGroup K) :=
  fun h => not_isSemisimple_multiplicativeGroup K h.1

/-- The covering group has to be smooth (the source's remark on `G × α_p → G`, here with
`μ_p → 1`): in characteristic `p` the trivial group is simply connected, although the group
`μ_p` of `p`-th roots of unity, connected and not smooth, maps onto it by a central isogeny (in
the sense of `AffineGroupScheme.IsCentralIsogeny`) that is not an isomorphism.
Catalogue: nt-def-simply-connected-semisimple-algebraic-group. -/
theorem isSimplyConnected_trivialGroup_and_nonsmooth_cover (p : ℕ) [Fact p.Prime] [CharP K p] :
    AlgebraicGroup.IsSimplyConnected (TrivialGroupScheme.trivialGroup K) ∧
      ¬ AffineGroupScheme.IsSmooth (diagonalizableGroup K fun _ : Fin 1 => p) ∧
      AffineGroupScheme.IsConnected (diagonalizableGroup K fun _ : Fin 1 => p) ∧
      ∃ φ : (diagonalizableGroup K fun _ : Fin 1 => p) ⟶ TrivialGroupScheme.trivialGroup K,
        AffineGroupScheme.IsCentralIsogeny φ ∧ ¬ IsIso φ := by
  have hp : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hsub : ∀ R, Subsingleton ((TrivialGroupScheme.trivialGroup K).obj R) := fun _ =>
    inferInstanceAs (Subsingleton PUnit)
  have hsc : AlgebraicGroup.IsSimplyConnected (TrivialGroupScheme.trivialGroup K) :=
    isSimplyConnected_trivialGroup K
  obtain ⟨φ, -⟩ : ∃ _ : (diagonalizableGroup K fun _ : Fin 1 => p) ⟶
      TrivialGroupScheme.trivialGroup K, True :=
    ⟨SimplyConnectedCoverExample.toTrivial K _, trivial⟩
  have hiso : AffineGroupScheme.IsCentralIsogeny φ := by
    refine ⟨fun y => ⟨1, (hsub _).elim _ _⟩, ?_,
      fun R x _ => ⟨Subgroup.mem_top x, fun S _ h _ => MuP.mu_obj_mul_comm K _ S _ h⟩⟩
    have := MuP.finite_mu_obj K p K̄
    exact Finite.of_injective (fun x : (φ.app K̄).hom.ker => x.1) Subtype.val_injective
  have hnot : ¬ IsIso φ := by
    intro _
    obtain ⟨R, x, hx⟩ := MuP.exists_mu_obj_ne_one K p (Fact.out : p.Prime).ne_one
    exact hx ((ConcreteCategory.bijective_of_isIso (φ.app R)).1 ((hsub R).elim _ _))
  exact ⟨hsc, fun hs => hnot (hsc.2.2 _ inferInstance φ hs (MuP.isConnected_mu K p) hiso),
    MuP.isConnected_mu K p, φ, hiso, hnot⟩

/-- A central isogeny (`AffineGroupScheme.IsCentralIsogeny`) from a smooth connected group onto a
simply connected group is bijective on `R`-points, for every `R`.
Catalogue: nt-def-simply-connected-semisimple-algebraic-group. -/
theorem bijective_app_of_isSimplyConnected {G G' : CommAlgCat.{u} K ⥤ GrpCat.{u}}
    [(G ⋙ forget GrpCat).IsCorepresentable] [(G' ⋙ forget GrpCat).IsCorepresentable]
    (hG : AlgebraicGroup.IsSimplyConnected G) {φ : G' ⟶ G} (hs : AffineGroupScheme.IsSmooth G')
    (hc : AffineGroupScheme.IsConnected G') (hφ : AffineGroupScheme.IsCentralIsogeny φ)
    (R : CommAlgCat.{u} K) : Function.Bijective (φ.app R).hom := by
  have := hG.2.2 G' inferInstance φ hs hc hφ
  exact ConcreteCategory.bijective_of_isIso (φ.app R)

section SL2

/-- The basic example: `SL₂` is semisimple over every field. Over the algebraic closure a smooth
connected normal solvable subgroup of `SL₂` has at most the points `±1`, and being connected and
reduced it is trivial.
Catalogue: nt-def-semisimple-algebraic-group. -/
theorem isSemisimple_sl2 : AlgebraicGroup.IsSemisimple (AlgebraicGroup.SL2.functor K) :=
  ⟨AlgebraicGroup.SL2.isSmooth_functor K, AlgebraicGroup.SL2.range_eq_bot_of_isSolvable K⟩

/-- This example is not degenerate: `SL₂(K̄)` is not commutative, so `SL₂` is neither the trivial
group nor a torus.
Catalogue: nt-def-semisimple-algebraic-group. -/
theorem exists_mul_ne_mul_sl2 :
    ∃ a b : (AlgebraicGroup.SL2.functor K).obj (.of K (AlgebraicClosure K)), a * b ≠ b * a :=
  AlgebraicGroup.SL2.exists_mul_ne_mul K _

/-- There are semisimple groups with noncommutative points: the notion is not confined to the
trivial group.
Catalogue: nt-def-semisimple-algebraic-group. -/
theorem exists_isSemisimple_and_mul_ne_mul :
    ∃ (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) (_ : (G ⋙ forget GrpCat).IsCorepresentable),
      AlgebraicGroup.IsSemisimple G ∧
        ∃ a b : G.obj (.of K (AlgebraicClosure K)), a * b ≠ b * a :=
  ⟨AlgebraicGroup.SL2.functor K, inferInstance, isSemisimple_sl2 K, exists_mul_ne_mul_sl2 K⟩

/-- `SL₂` is pseudo-semisimple over every field: smooth, connected, without nontrivial smooth
connected normal solvable `K`-subgroup, and `SL₂(K̄)` is its own commutator subgroup.
Catalogue: nt-def-pseudo-semisimple-group. -/
theorem isPseudoSemisimple_sl2 :
    AlgebraicGroup.IsPseudoSemisimple (AlgebraicGroup.SL2.functor K) := by
  classical
  refine ⟨AlgebraicGroup.SL2.isSmooth_functor K, AlgebraicGroup.SL2.isConnected_functor K,
    fun N hN R =>
      AlgebraicGroup.SL2.range_eq_bot_of_isSolvable_points K N (hN.isSolvable_points _) R, ?_⟩
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1, -1} : Finset (AlgebraicClosure K))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
  exact Matrix.SL2.commutator_eq_top ha.1
    fun h => (sq_eq_one_iff.1 h).elim ha.2.1 ha.2.2

end SL2

section SimplyConnectedSL2

/-- The basic example: `SL₂` over an algebraically closed field, of any characteristic, is simply
connected.
Catalogue: nt-def-simply-connected-semisimple-algebraic-group. -/
theorem isSimplyConnected_sl2 [IsAlgClosed K] :
    AlgebraicGroup.IsSimplyConnected (AlgebraicGroup.SL2.functor K) :=
  ⟨isSemisimple_sl2 K, AlgebraicGroup.SL2.isConnected_functor K,
    fun _ _ _ hs hc hφ => AlgebraicGroup.SL2.isIso_of_isCentralIsogeny hφ hs hc⟩

/-- The `p`-th power map of an algebra over a field of characteristic `p`. -/
def powChar (p : ℕ) [Fact p.Prime] [CharP K p] (R : CommAlgCat.{u} K) : R →+* R where
  toFun x := x ^ p
  map_one' := one_pow p
  map_mul' x y := mul_pow x y p
  map_zero' := zero_pow (Fact.out : p.Prime).ne_zero
  map_add' x y := by
    obtain ⟨r, hr⟩ := (Commute.all x y).exists_add_pow_prime_eq (Fact.out : p.Prime)
    rw [hr, ← map_natCast (algebraMap K R) p, CharP.cast_eq_zero, map_zero, zero_mul, zero_mul,
      zero_mul, add_zero]

/-- The Frobenius endomorphism of `SL₂`. -/
def frobeniusSL2 (p : ℕ) [Fact p.Prime] [CharP K p] :
    AlgebraicGroup.SL2.functor K ⟶ AlgebraicGroup.SL2.functor K where
  app R := GrpCat.ofHom (Matrix.SpecialLinearGroup.map (powChar K p R))
  naturality R S f := GrpCat.hom_ext <| MonoidHom.ext fun g => by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    exact (map_pow f.hom (g.1 i j) p).symm

/-- Centrality cannot be dropped: in characteristic `p` the group `SL₂` is simply connected,
although its Frobenius is onto on `K̄`-points with finite kernel and is no isomorphism; hence the
kernel of Frobenius is not central.
Catalogue: nt-def-simply-connected-semisimple-algebraic-group. -/
theorem isSimplyConnected_sl2_and_frobenius [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] :
    AlgebraicGroup.IsSimplyConnected (AlgebraicGroup.SL2.functor K) ∧
      Function.Surjective ((frobeniusSL2 K p).app K̄).hom ∧
      Finite ((frobeniusSL2 K p).app K̄).hom.ker ∧ ¬ IsIso (frobeniusSL2 K p) ∧
      ¬ AffineGroupScheme.IsCentralIsogeny (frobeniusSL2 K p) := by
  have hp := (Fact.out : p.Prime)
  have hcp : CharP (AlgebraicClosure K) p :=
    charP_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective p
  have hinj : Function.Injective fun x : AlgebraicClosure K => x ^ p :=
    frobenius_inj (AlgebraicClosure K) p
  have hnot : ¬ IsIso (frobeniusSL2 K p) := by
    intro _
    let g : (AlgebraicGroup.SL2.functor K).obj (.of K (DualNumber K)) :=
      (⟨!![1, DualNumber.eps; 0, 1], by simp [Matrix.det_fin_two]⟩ :
        Matrix.SpecialLinearGroup (Fin 2) (DualNumber K))
    have h : ((frobeniusSL2 K p).app (.of K (DualNumber K))).hom g = 1 := by
      apply Matrix.SpecialLinearGroup.ext
      intro i j
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hp.two_le
      have he : (DualNumber.eps : DualNumber K) ^ p = 0 := by
        rw [hm, pow_add, pow_two, DualNumber.eps_mul_eps, zero_mul]
      change (g.1 i j) ^ p = (1 : Matrix (Fin 2) (Fin 2) (DualNumber K)) i j
      fin_cases i <;> fin_cases j <;> simp [g, he, hp.ne_zero]
    have h1 := (ConcreteCategory.bijective_of_isIso ((frobeniusSL2 K p).app _)).1
      (h.trans (map_one _).symm)
    have h01 := congrArg (fun x : Matrix.SpecialLinearGroup (Fin 2) (DualNumber K) => x 0 1) h1
    have h2 := congrArg TrivSqZeroExt.snd h01
    exact one_ne_zero ((h2.trans (by rfl)) : (1 : K) = 0)
  have hsc := isSimplyConnected_sl2 K
  refine ⟨hsc, fun y => ?_, ?_, hnot, fun h => hnot (hsc.2.2 _ inferInstance _
    (AlgebraicGroup.SL2.isSmooth_functor K) (AlgebraicGroup.SL2.isConnected_functor K) h)⟩
  · choose r hr using fun i j =>
      IsAlgClosed.exists_pow_nat_eq ((y : Matrix.SpecialLinearGroup (Fin 2) _).1 i j) hp.pos
    refine ⟨(⟨Matrix.of r, hinj ?_⟩ : Matrix.SpecialLinearGroup (Fin 2) (AlgebraicClosure K)),
      Matrix.SpecialLinearGroup.ext _ _ hr⟩
    change (Matrix.of r).det ^ p = 1 ^ p
    rw [one_pow, ← y.2, ← frobenius_def, RingHom.map_det]
    exact congrArg Matrix.det (Matrix.ext hr)
  · have : Subsingleton ((frobeniusSL2 K p).app K̄).hom.ker := by
      refine ⟨fun x y => Subtype.ext (Matrix.SpecialLinearGroup.ext _ _ fun i j => hinj ?_)⟩
      have h := x.2.trans y.2.symm
      exact congrArg
        (fun z : Matrix.SpecialLinearGroup (Fin 2) (AlgebraicClosure K) => z i j) h
    infer_instance

end SimplyConnectedSL2

section AdjointCover

open ShimuraDatum.ConnectedDatumSanity
open ShimuraDatum.ConnectedDatumSanity.GL2Model ShimuraDatum.ConnectedDatumSanity.PGL2Semisimple

/-- A matrix of determinant one as an invertible matrix. -/
def incl (R : CommAlgCat.{0} ℚ) : (AlgebraicGroup.SL2.functor ℚ).obj R →* GL2.obj R :=
  _root_.Matrix.SpecialLinearGroup.toGL

/-- `Ad : SL₂ → SO(q)`, the restriction of `Ad : GL₂ → SO(q)`. -/
def ad : AlgebraicGroup.SL2.functor ℚ ⟶ PGL2 where
  app R := GrpCat.ofHom ((adGL R).comp (incl R))
  naturality R S f := GrpCat.hom_ext (MonoidHom.ext fun g => by
    have h := congrArg (fun φ => (GrpCat.Hom.hom φ) (incl R g)) (adNat.naturality f)
    refine Eq.trans ?_ h
    exact congrArg (adGL S) (Units.ext rfl))

/-- The kernel of `Ad` consists of scalar matrices, so it is central in `SL₂` over every
`ℚ`-algebra. -/
theorem ker_le_center (R : CommAlgCat.{0} ℚ) :
    (ad.app R).hom.ker ≤ AlgebraicGroup.center (AlgebraicGroup.SL2.functor ℚ) R := by
  intro g hg
  obtain ⟨h01, h10, h00⟩ := isScalarG_of_adGL (incl R g) hg
  refine ⟨trivial, fun S f h _ => ?_⟩
  apply _root_.Matrix.SpecialLinearGroup.ext
  intro i j
  change ((g.1.map f.hom) * h.1) i j = (h.1 * g.1.map f.hom) i j
  have e01 : g.1 0 1 = 0 := h01
  have e10 : g.1 1 0 = 0 := h10
  have e00 : g.1 0 0 = g.1 1 1 := h00
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, e01, e10, e00] <;> ring

/-- `Ad : SL₂ → SO(q)` is a central isogeny. -/
theorem isCentralIsogeny_ad : AlgebraicGeometry.AffineGroupScheme.IsCentralIsogeny ad := by
  refine ⟨fun y => ?_, ?_, ker_le_center⟩
  · obtain ⟨A, hA⟩ := mem_range_adGL y
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq
      (A : Matrix (Fin 2) (Fin 2) (AlgebraicClosure ℚ)).det two_pos
    have hd : (A : Matrix (Fin 2) (Fin 2) (AlgebraicClosure ℚ)).det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).1 A.isUnit).ne_zero
    have hs0 : s ≠ 0 := fun h => hd (by rw [← hs, h, zero_pow two_ne_zero])
    let g : _root_.Matrix.SpecialLinearGroup (Fin 2) (AlgebraicClosure ℚ) :=
      ⟨s⁻¹ • (A : Matrix (Fin 2) (Fin 2) (AlgebraicClosure ℚ)), by
        rw [Matrix.det_smul, Fintype.card_fin, ← hs, ← mul_pow, inv_mul_cancel₀ hs0, one_pow]⟩
    refine ⟨g, ?_⟩
    have hscalar : IsScalarG (A⁻¹ * _root_.Matrix.SpecialLinearGroup.toGL g) := by
      have : ((A⁻¹ * _root_.Matrix.SpecialLinearGroup.toGL g : GL (Fin 2) (AlgebraicClosure ℚ)) :
          Matrix (Fin 2) (Fin 2) (AlgebraicClosure ℚ)) = s⁻¹ • 1 := by
        rw [Units.val_mul, _root_.Matrix.SpecialLinearGroup.coe_GL_coe_matrix, Matrix.mul_smul,
          Units.inv_mul]
      simp [IsScalarG, this]
    have h1 := adGL_of_isScalarG _ hscalar
    rw [map_mul, map_inv, inv_mul_eq_one] at h1
    exact h1.symm.trans hA
  · refine Finite.of_injective (β := ({1, -1} : Set (AlgebraicClosure ℚ)))
      (fun g => ⟨g.1.1 0 0, ?_⟩) ?_
    · obtain ⟨h01, h10, h00⟩ := isScalarG_of_adGL (incl _ g.1) g.2
      have hdet := g.1.2
      rw [Matrix.det_fin_two] at hdet
      have e01 : g.1.1 0 1 = 0 := h01
      have e00 : g.1.1 0 0 = g.1.1 1 1 := h00
      rw [e01, ← e00, zero_mul, sub_zero] at hdet
      exact (mul_self_eq_one_iff.1 hdet)
    · intro g g' h
      obtain ⟨a01, a10, a00⟩ := isScalarG_of_adGL (incl _ g.1) g.2
      obtain ⟨b01, b10, b00⟩ := isScalarG_of_adGL (incl _ g'.1) g'.2
      have h0 : g.1.1 0 0 = g'.1.1 0 0 := congrArg Subtype.val h
      refine Subtype.ext (_root_.Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_)
      fin_cases i <;> fin_cases j
      · exact h0
      · exact a01.trans b01.symm
      · exact a10.trans b10.symm
      · exact a00.symm.trans (h0.trans b00)

/-- `Ad : SL₂ → SO(q)` is not an isomorphism: `-1` goes to `1`. -/
theorem not_isIso_ad : ¬ IsIso ad := by
  intro _
  let R : CommAlgCat.{0} ℚ := CommAlgCat.of ℚ ℚ
  let g : _root_.Matrix.SpecialLinearGroup (Fin 2) ℚ := ⟨!![-1, 0; 0, -1], by simp [Matrix.det_fin_two]⟩
  have hg : adGL ℚ (_root_.Matrix.SpecialLinearGroup.toGL g) = 1 :=
    adGL_of_isScalarG _ ⟨rfl, rfl, rfl⟩
  have h1 : g = 1 :=
    (ConcreteCategory.bijective_of_isIso (ad.app R)).1 (hg.trans (map_one (ad.app R).hom).symm)
  have := congrArg (fun m : _root_.Matrix.SpecialLinearGroup (Fin 2) ℚ => m.1 0 0) h1
  norm_num [g] at this

/-- A cover by a nontrivial isogeny: `PGL₂` over `ℚ` is connected and semisimple, and it is not
simply connected, since `SL₂ → PGL₂` is a central cover that is not an isomorphism.
Catalogue: nt-def-simply-connected-semisimple-algebraic-group. -/
theorem not_isSimplyConnected_PGL2 :
    letI := isCorepresentable_PGL2
    AlgebraicGroup.IsSemisimple PGL2 ∧
      AlgebraicGeometry.AffineGroupScheme.IsConnected PGL2 ∧
      ¬ AlgebraicGroup.IsSimplyConnected PGL2 := by
  let _ := isCorepresentable_PGL2
  exact ⟨isSemisimple_PGL2, isConnected_PGL2, fun h => not_isIso_ad
    (h.2.2 (AlgebraicGroup.SL2.functor ℚ) inferInstance ad (AlgebraicGroup.SL2.isSmooth_functor ℚ) (AlgebraicGroup.SL2.isConnected_functor ℚ)
      isCentralIsogeny_ad)⟩

/-- Some connected semisimple group over `ℚ` is not simply connected, namely `PGL₂`, covered by
`SL₂`.
Catalogue: nt-def-simply-connected-semisimple-algebraic-group. -/
theorem exists_isSemisimple_not_isSimplyConnected :
    ∃ (G : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}) (_ : (G ⋙ forget GrpCat).IsCorepresentable),
      AlgebraicGroup.IsSemisimple G ∧ AlgebraicGeometry.AffineGroupScheme.IsConnected G ∧
        ¬ AlgebraicGroup.IsSimplyConnected G :=
  ⟨PGL2, isCorepresentable_PGL2, not_isSimplyConnected_PGL2⟩

end AdjointCover

section TrivialChain

open MonoidalCategory

variable (k : Type u) [Field k]

/-- The trivial group scheme `1 = Spec k` over `k`, the terminal object of `Over (Spec k)`. -/
abbrev trivialScheme : Over (Spec (.of k)) := Over.mk (𝟙 (Spec (.of k)))

/-- The group structure of `1 = Spec k`, the monoidal unit of `Over (Spec k)`. -/
scoped instance grpObjTrivialScheme : GrpObj (Over.mk (𝟙 (Spec (.of k)))) :=
  inferInstanceAs (GrpObj (𝟙_ (Over (Spec (.of k)))))

/-- A scheme over `k` has exactly one morphism to `Spec k` over `k`. -/
scoped instance subsingleton_hom_trivialScheme (X : Over (Spec (.of k))) :
    Subsingleton (X ⟶ trivialScheme k) :=
  ⟨fun a b => Over.OverMorphism.ext (by simpa using (Over.w a).trans (Over.w b).symm)⟩

/-- The points of `1` are a point. -/
instance subsingleton_trivialPoints (R : CommAlgCat.{u} k) :
    Subsingleton ((GroupScheme.pointsFunctor (trivialScheme k)).obj R) :=
  inferInstanceAs (Subsingleton (_ ⟶ trivialScheme k))

/-- The points of `1`, as a type, are a point. -/
instance subsingleton_trivialPoints_forget (R : CommAlgCat.{u} k) :
    Subsingleton ((GroupScheme.pointsFunctor (trivialScheme k) ⋙ forget GrpCat).obj R) :=
  inferInstanceAs (Subsingleton ((GroupScheme.pointsFunctor (trivialScheme k)).obj R))

/-- `k` corepresents the points of `1 = Spec k`. -/
def trivialPointsCorep :
    (GroupScheme.pointsFunctor (trivialScheme k) ⋙ forget GrpCat).CorepresentableBy
      (CommAlgCat.of k k) where
  homEquiv {Y} :=
    { toFun := fun _ => 1
      invFun := fun _ => CommAlgCat.ofHom (Algebra.ofId k Y)
      left_inv := fun _ => CommAlgCat.hom_ext (Subsingleton.elim _ _)
      right_inv := fun _ => Subsingleton.elim _ _ }
  homEquiv_comp _ _ := Subsingleton.elim _ _

instance : (GroupScheme.pointsFunctor (trivialScheme k) ⋙ forget GrpCat).IsCorepresentable :=
  (trivialPointsCorep k).isCorepresentable

/-- `1` as a closed subgroup scheme of itself. -/
abbrev trivialClosedSelf : GroupScheme.ClosedSubgroup (trivialScheme k) where
  X := trivialScheme k
  incl := 𝟙 _
  isClosedImmersion := by
    rw [Over.id_left]
    infer_instance

/-- `1` is its own identity component: `Spec k` is connected. -/
theorem range_trivialClosedSelf :
    Set.range (trivialClosedSelf k).incl.left =
      GroupScheme.identityComponent (trivialScheme k) := by
  have : ConnectedSpace (trivialScheme k).left := inferInstanceAs (ConnectedSpace (Spec (.of k)))
  rw [GroupScheme.identityComponent, PreconnectedSpace.connectedComponent_eq_univ]
  exact Set.range_eq_univ.mpr fun x => ⟨x, rfl⟩

/-- `𝟙 : Spec k → Spec k` is smooth. -/
theorem smooth_trivialScheme : Smooth (trivialScheme k).hom := by
  change Smooth (𝟙 _)
  infer_instance

/-- `1` is its own affine part. -/
theorem isAffinePart_trivialClosedSelf [PerfectField k] : (trivialClosedSelf k).IsAffinePart := by
  refine ⟨smooth_trivialScheme k, ?_, ⟨smooth_trivialScheme k,
    inferInstanceAs (ConnectedSpace (Spec (.of k))), inferInstanceAs (IsAffine (Spec (.of k)))⟩,
    fun H' _ T x _ => ⟨x, Category.comp_id x⟩⟩
  change QuasiCompact (𝟙 _)
  infer_instance

/-- The points of `1` form a linear group, through `GL_0`. -/
theorem isLinear_trivialPoints : IsLinear (GroupScheme.pointsFunctor (trivialScheme k)) :=
  ⟨PUnit.{u + 1}, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    SimplyConnectedCoverExample.toTrivial k _ ≫ unitHom k _,
    isClosedEmbedding_of_comp_eq_id _ (SimplyConnectedCoverExample.toTrivial k _ ≫ unitHom k _)
      (NatTrans.ext (funext fun _ => GrpCat.hom_ext (MonoidHom.ext fun _ =>
        Subsingleton.elim _ _)))⟩

/-- Any subgroup of the points of `1` is contained in any other. -/
theorem range_le_of_trivialPoints {N N' : CommAlgCat.{u} k ⥤ GrpCat.{u}}
    (i : N ⟶ GroupScheme.pointsFunctor (trivialScheme k))
    (i' : N' ⟶ GroupScheme.pointsFunctor (trivialScheme k)) (R : CommAlgCat.{u} k) :
    (i.app R).hom.range ≤ (i'.app R).hom.range := fun x _ => by
  rw [Subsingleton.elim x 1]
  exact Subgroup.one_mem _

end TrivialChain

section GaChain

open Polynomial TensorProduct AdditiveGroupHopf DiagonalTorusGL
open scoped AdditiveGroupHopf MonObj

/-- The additive group `𝔾_a = Spec ℚ[X]` over `Spec ℚ`, the group scheme of the Hopf algebra
`ℚ[X]` with `X` primitive and antipode `X ↦ -X`. -/
abbrev gaScheme : Over (Spec (.of ℚ)) := (Spec (.of ℚ[X])).asOver (Spec (.of ℚ))

/-- The points of `𝔾_a` are the additive groups: `𝔾_a(R) ≅ (Spec R ⟶ 𝔾_a)`,
`r ↦ Spec (X ↦ r)`, an isomorphism of group functors. -/
def pointsIso : additiveGroup ℚ ≅ GroupScheme.pointsFunctor gaScheme :=
  NatIso.ofComponents
    (fun R => MulEquiv.toGrpIso ((convEquiv R).trans Spec.mapMulEquiv))
    (fun {R S} φ => by
      ext r
      apply Over.OverMorphism.ext
      change Spec.map (CommRingCat.ofHom
          ((aeval (φ.hom (Multiplicative.toAdd (α := R) r)) : ℚ[X] →ₐ[ℚ] S) : ℚ[X] →+* S)) =
        Spec.map (CommRingCat.ofHom (φ.hom : R →+* S)) ≫
          Spec.map (CommRingCat.ofHom
            ((aeval (Multiplicative.toAdd (α := R) r) : ℚ[X] →ₐ[ℚ] R) : ℚ[X] →+* R))
      rw [← Spec.map_comp]
      congr 1
      ext1
      apply Polynomial.ringHom_ext
      · intro a
        simp only [ConcreteCategory.hom_ofHom, RingHom.coe_coe, aeval_C, CommRingCat.hom_comp,
          RingHom.coe_comp, Function.comp_apply, AlgHom.commutes]
      · simp only [ConcreteCategory.hom_ofHom, RingHom.coe_coe, aeval_X, CommRingCat.hom_comp,
          RingHom.coe_comp, Function.comp_apply])

/-- `ℚ[X]` corepresents the points of `𝔾_a = Spec ℚ[X]`. -/
def gaPointsCorep : (GroupScheme.pointsFunctor gaScheme ⋙ forget GrpCat).CorepresentableBy
    (CommAlgCat.of ℚ ℚ[X]) :=
  (additiveGroupCorep ℚ).ofIso (Functor.isoWhiskerRight pointsIso (forget GrpCat))

/-- The points of `𝔾_a` are corepresentable (by `ℚ[X]`). -/
scoped instance isCorepresentable_gaPoints :
    (GroupScheme.pointsFunctor gaScheme ⋙ forget GrpCat).IsCorepresentable :=
  gaPointsCorep.isCorepresentable

/-- The points of `𝔾_a = Spec ℚ[X]` form a smooth group: `ℚ̄[X]` is reduced. -/
theorem isSmooth_gaPoints : IsSmooth (GroupScheme.pointsFunctor gaScheme) := by
  let e := CommAlgCat.algEquivOfIso gaPointsCorep.isoCoreprX
  refine ⟨Algebra.FiniteType.equiv (inferInstanceAs (Algebra.FiniteType ℚ ℚ[X])) e, ?_⟩
  have : Algebra.IsGeometricallyReduced ℚ ℚ[X] := by
    rw [Algebra.isGeometricallyReduced_field_iff]
    exact isReduced_of_injective (polyEquivTensor ℚ (AlgebraicClosure ℚ)).symm
      (polyEquivTensor ℚ (AlgebraicClosure ℚ)).symm.injective
  exact Algebra.IsGeometricallyReduced.of_injective e.symm.toAlgHom e.symm.injective

/-- The points of `𝔾_a = Spec ℚ[X]` form a connected group: `Spec ℚ[X]` is irreducible. -/
theorem isConnected_gaPoints :
    AffineGroupScheme.IsConnected (GroupScheme.pointsFunctor gaScheme) := by
  let e := PrimeSpectrum.homeomorphOfRingEquiv
    (CommAlgCat.algEquivOfIso gaPointsCorep.isoCoreprX).toRingEquiv
  exact e.connectedSpace_iff.mp inferInstance

/-- The points of `𝔾_a` commute. -/
theorem gaPoints_mul_comm (R : CommAlgCat.{0} ℚ)
    (a b : (GroupScheme.pointsFunctor gaScheme).obj R) : a * b = b * a := by
  apply (ConcreteCategory.bijective_of_isIso (pointsIso.inv.app R)).1
  change (pointsIso.inv.app R).hom (a * b) = (pointsIso.inv.app R).hom (b * a)
  rw [map_mul, map_mul]
  exact @mul_comm (Multiplicative R) _ _ _

/-- `𝔾_a` as a smooth connected normal subgroup of itself. -/
def gaSelf : SmoothConnectedNormalSubgroup (GroupScheme.pointsFunctor gaScheme) :=
  selfSubgroup ℚ _ isSmooth_gaPoints isConnected_gaPoints

/-- The ring isomorphism `End(R ⊗_ℚ ℚ²) ≃ M₂(R)` underlying `glMatEquiv` (standard basis). -/
def glRingEquiv (R : Type) [CommRing R] [Algebra ℚ R] :
    Module.End R (R ⊗[ℚ] (Fin 2 → ℚ)) ≃+* Matrix (Fin 2) (Fin 2) R :=
  ((stdEquiv ℚ 2 R).conjRingEquiv).trans
    (LinearMap.toMatrixAlgEquiv' (R := R) (n := Fin 2)).toRingEquiv

/-- The faithful representation `𝔾_a → GL₂`, `r ↦ [[1, r], [0, 1]]`. -/
def unipRep : additiveGroup ℚ ⟶ Module.generalLinearGroupFunctor ℚ (Fin 2 → ℚ) where
  app R := GrpCat.ofHom (((glMatEquiv ℚ 2 R).symm.toMonoidHom).comp (unipMat R))
  naturality R S φ := GrpCat.hom_ext (MonoidHom.ext fun (r : Multiplicative R) =>
    (glMatEquiv ℚ 2 S).injective (by
      change glMatEquiv ℚ 2 S ((glMatEquiv ℚ 2 S).symm (unipMat S
          (Multiplicative.ofAdd (φ.hom (Multiplicative.toAdd r))))) =
        glMatEquiv ℚ 2 S (Units.map (Module.End.baseChangeAlgHom φ.hom)
          ((glMatEquiv ℚ 2 R).symm (unipMat R r)))
      rw [glMatEquiv_map, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
      apply Units.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [unipMat]))

/-- `[[1, r], [0, 1]] - 1` is nilpotent. -/
theorem isNilpotent_unipRep (R : CommAlgCat.{0} ℚ) (r : (additiveGroup ℚ).obj R) :
    IsNilpotent (Units.val (α := Module.End R (R ⊗[ℚ] (Fin 2 → ℚ)))
      ((unipRep.app R).hom r) - 1) := by
  let u : (Module.End R (R ⊗[ℚ] (Fin 2 → ℚ)))ˣ := (unipRep.app R).hom r
  have h : glRingEquiv R (u : Module.End R (R ⊗[ℚ] (Fin 2 → ℚ))) =
      (unipMat R r : Matrix (Fin 2) (Fin 2) R) :=
    congrArg Units.val ((glMatEquiv ℚ 2 R).apply_symm_apply (unipMat R r))
  change IsNilpotent ((u : Module.End R (R ⊗[ℚ] (Fin 2 → ℚ))) - 1)
  refine ⟨2, (glRingEquiv R).injective ?_⟩
  have hs := map_sub (glRingEquiv R) (u : Module.End R (R ⊗[ℚ] (Fin 2 → ℚ))) 1
  rw [map_one, h] at hs
  rw [map_pow, hs, map_zero]
  exact unipMat_sub_one_sq R r

/-- The representation `Spec R ⟶ 𝔾_a ↦ [[1, r], [0, 1]]` of the points of `𝔾_a` is faithful. -/
theorem isFaithful_gaRep : Representation.IsFaithful (pointsIso.inv ≫ unipRep) := by
  let A := CommAlgCat.of ℚ ℚ[X]
  refine isClosedEmbedding_of_corep gaPointsCorep (glCorep ℚ 2) _ ?_
  set c' := (glCorep ℚ 2).homEquiv.symm (((pointsIso.inv ≫ unipRep).app A).hom
    (gaPointsCorep.homEquiv (𝟙 A)))
  have hx : (pointsIso.inv.app A).hom (gaPointsCorep.homEquiv (𝟙 A)) =
      (additiveGroupCorep ℚ).homEquiv (𝟙 A) :=
    congrArg (fun f => f.hom ((additiveGroupCorep ℚ).homEquiv (𝟙 A)))
      (pointsIso.hom_inv_id_app A)
  have hg : glMatEquiv ℚ 2 A (((pointsIso.inv ≫ unipRep).app A).hom
      (gaPointsCorep.homEquiv (𝟙 A))) = unipMat A ((additiveGroupCorep ℚ).homEquiv (𝟙 A)) := by
    rw [← hx]
    exact MulEquiv.apply_symm_apply _ _
  have hX : (X : ℚ[X]) ∈ c'.hom.range :=
    (AlgHom.mem_range _).mpr ⟨Ideal.Quotient.mk _ (MvPolynomial.X (false, 0, 1)),
      (glCorep_symm_apply ℚ 2 _ _ false 0 1).trans (by rw [if_neg Bool.false_ne_true, hg]; rfl)⟩
  have htop : c'.hom.range = ⊤ := by
    rw [eq_top_iff, ← Polynomial.adjoin_X]
    exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr hX)
  intro y
  exact (AlgHom.mem_range _).mp (htop ▸ Algebra.mem_top)

/-- `𝔾_a` as a closed subgroup scheme of itself. -/
abbrev gaClosedSelf : GroupScheme.ClosedSubgroup gaScheme where
  X := gaScheme
  incl := 𝟙 gaScheme
  isClosedImmersion := by
    rw [Over.id_left]
    infer_instance

/-- `𝔾_a` is its own identity component: `Spec ℚ[X]` is connected. -/
theorem range_gaClosedSelf :
    Set.range gaClosedSelf.incl.left = GroupScheme.identityComponent gaScheme := by
  have : ConnectedSpace gaScheme.left := inferInstanceAs (ConnectedSpace (Spec (.of ℚ[X])))
  rw [GroupScheme.identityComponent, PreconnectedSpace.connectedComponent_eq_univ]
  exact Set.range_eq_univ.mpr fun x => ⟨x, rfl⟩

/-- `Spec ℚ[X] → Spec ℚ` is smooth. -/
theorem smooth_gaScheme : Smooth gaScheme.hom := by
  change Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ[X])))
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  change (algebraMap ℚ ℚ[X]).Smooth
  rw [RingHom.smooth_algebraMap]
  constructor <;> infer_instance

/-- `𝔾_a` is its own affine part. -/
theorem isAffinePart_gaClosedSelf : gaClosedSelf.IsAffinePart := by
  have : ConnectedSpace gaScheme.left := inferInstanceAs (ConnectedSpace (Spec (.of ℚ[X])))
  refine ⟨smooth_gaScheme, ?_, ⟨smooth_gaScheme, inferInstance, ?_⟩, fun H' _ T x _ => ?_⟩
  · change QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ[X])))
    infer_instance
  · change IsAffine (Spec (.of ℚ[X]))
    infer_instance
  · exact ⟨x, Category.comp_id x⟩

end GaChain

end AlgebraicGeometry.AffineGroupScheme.SemisimpleExample
