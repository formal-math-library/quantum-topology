import Canon.AlgebraicGeometry.EtaleCohomology.Site

universe v₁ v₂ u₁ u₂ u

open CategoryTheory Opposite Limits

namespace AlgebraicGeometry.Scheme

/-- The empty family covers the empty scheme in `X_et`, so for a sheaf of sets `F` on `X_et`
the set `F(∅)` has exactly one element.
Catalogue: nt-def-sheaf-condition-for-a-grothendieck-topology. -/
theorem nonempty_unique_obj_empty_of_isSheaf (X : Scheme.{u})
    (F : Sheaf (smallEtaleTopology X) (Type u)) :
    Nonempty (Unique (F.obj.obj (op (Etale.mk (Scheme.emptyTo X))))) := by
  have hcov := (ofArrows_mem_smallEtaleTopology_iff (W := Etale.mk (Scheme.emptyTo X))
    (Z := (PEmpty.elim : PEmpty.{1} → X.Etale)) (fun i => i.elim)).2
    (Set.eq_univ_of_forall fun x => isEmptyElim (α := (∅ : Scheme.{u})) x)
  have hbot : (⊥ : Sieve (Etale.mk (Scheme.emptyTo X))) ∈ smallEtaleTopology X _ := by
    refine (smallEtaleTopology X).superset_covering ?_ hcov
    rintro _ _ ⟨_, _, _, ⟨i⟩, _⟩
    exact i.elim
  exact ⟨Types.isTerminalEquivUnique _ (Sheaf.isTerminalOfBotCover F _ hbot)⟩

/-- A pair `(U, u)` of an étale `U → X` and a point `u ∈ U` underlies an étale neighbourhood of
`x` exactly when `u` maps to `x`.
Catalogue: nt-def-tale-neighbourhood. -/
theorem exists_etaleNeighborhood_iff {X : Scheme.{u}} (x : X) (U : X.Etale) (u : U.left) :
    (∃ N : X.EtaleNeighborhood x, (⟨N.U, N.pt⟩ : Σ V : X.Etale, V.left) = ⟨U, u⟩) ↔
      U.hom u = x := by
  constructor
  · rintro ⟨⟨V, v, h⟩, e⟩
    obtain ⟨rfl, huv⟩ := Sigma.mk.inj_iff.mp e
    rw [← eq_of_heq huv]
    exact h
  · intro h
    exact ⟨⟨U, u, h⟩, rfl⟩

/-- Every point `x` has an étale neighbourhood: the identity `X → X` with the point `x` itself.
Catalogue: nt-def-tale-neighbourhood. -/
theorem nonempty_etaleNeighborhood (X : Scheme.{u}) (x : X) :
    Nonempty (X.EtaleNeighborhood x) :=
  ⟨⟨Etale.mk (𝟙 X), x, rfl⟩⟩

/-- For `y ≠ x`, the identity `X → X` with the point `y` is not an étale neighbourhood of `x`,
although `x` lies in the image of the identity.
Catalogue: nt-def-tale-neighbourhood. -/
theorem not_exists_etaleNeighborhood_id {X : Scheme.{u}} {x y : X} (hyx : y ≠ x) :
    ¬ ∃ N : X.EtaleNeighborhood x,
      (⟨N.U, N.pt⟩ : Σ V : X.Etale, V.left) = ⟨Etale.mk (𝟙 X), y⟩ := by
  rintro ⟨⟨V, v, h⟩, e⟩
  obtain ⟨rfl, hvy⟩ := Sigma.mk.inj_iff.mp e
  exact hyx ((congrArg (Etale.mk (𝟙 X)).hom (eq_of_heq hvy)).symm.trans h)

namespace GeometricPoint

variable {X : Scheme.{u}}

/-- The étale neighbourhoods of a geometric point form a cofiltered category (Milne's directed
system, over which stalks are taken).
Catalogue: nt-def-tale-neighbourhood-2. -/
theorem isCofiltered_etaleNeighborhood (x : X.GeometricPoint) :
    IsCofiltered x.EtaleNeighborhood :=
  inferInstance

/-- An étale neighbourhood `(U, ū)` of a geometric point `x̄` gives the étale neighbourhood
`(U, ū(pt))` of the image point of `x̄`.
Catalogue: nt-def-tale-neighbourhood-2. -/
theorem exists_etaleNeighborhood_of (x : X.GeometricPoint) (N : x.EtaleNeighborhood) :
    ∃ M : X.EtaleNeighborhood (x.hom default),
      (⟨M.U, M.pt⟩ : Σ V : X.Etale, V.left) = ⟨N.1, N.2.left (default : Spec (.of x.field))⟩ := by
  refine ⟨⟨N.1, N.2.left (default : Spec (.of x.field)), ?_⟩, rfl⟩
  have h : N.2.left ≫ N.1.hom = x.hom := Over.w N.2
  exact (Scheme.Hom.comp_apply _ _ _).symm.trans
    (congrArg (fun f : Spec (.of x.field) ⟶ X => f default) h)

/-- Every étale neighbourhood `(U, u)` of the image point of a geometric point `x̄` lifts to an
étale neighbourhood `(U, ū)` of `x̄` with `ū(pt) = u`, because `Ω` is separably closed.
Catalogue: nt-def-tale-neighbourhood. -/
theorem exists_etaleNeighborhood_lift (x : X.GeometricPoint)
    (M : X.EtaleNeighborhood (x.hom default)) :
    ∃ N : x.EtaleNeighborhood,
      (⟨N.1, N.2.left (default : Spec (.of x.field))⟩ : Σ V : X.Etale, V.left) = ⟨M.U, M.pt⟩ := by
  have : Etale M.U.hom := M.U.prop
  obtain ⟨l, hl, hpt⟩ := exists_fac_of_etale_of_isSepClosed M.U.hom x.hom M.pt M.hom_pt
  exact ⟨⟨M.U, Over.homMk l hl⟩, congrArg (Sigma.mk M.U) hpt⟩

end GeometricPoint

end AlgebraicGeometry.Scheme

namespace CategoryTheory.GrothendieckTopology

variable {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C)
  {A : Type u₂} [Category.{v₂} A]

/-- If `P` is already a sheaf, the identity `P ⟶ P` exhibits `P` as its own sheafification.
Catalogue: nt-def-sheafification. -/
theorem isSheafification_id {P : Cᵒᵖ ⥤ A} (hP : Presheaf.IsSheaf J P) :
    J.IsSheafification (𝟙 P) :=
  ⟨hP, (ObjectProperty.isLocal_iff_isIso _ _ hP hP).2 inferInstance⟩

/-- If `P` is not a sheaf, the identity of `P` is not a sheafification.
Catalogue: nt-def-sheafification. -/
theorem not_isSheafification_id {P : Cᵒᵖ ⥤ A} (hP : ¬ Presheaf.IsSheaf J P) :
    ¬ J.IsSheafification (𝟙 P) :=
  fun h => hP h.1

/-- A sheafification of a presheaf that is already a sheaf is an isomorphism.
Catalogue: nt-def-sheafification. -/
theorem isIso_of_isSheafification {P Q : Cᵒᵖ ⥤ A} (η : P ⟶ Q) (hP : Presheaf.IsSheaf J P)
    (h : J.IsSheafification η) : IsIso η :=
  (ObjectProperty.isLocal_iff_isIso _ η hP h.1).1 h.2

/-- On the small étale site, Mathlib's chosen sheafification `P ⟶ sheafify P` of a presheaf of
abelian groups is a sheafification.
Catalogue: nt-def-sheafification. -/
theorem isSheafification_toSheafify (X : AlgebraicGeometry.Scheme.{u})
    (P : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}) :
    (AlgebraicGeometry.Scheme.smallEtaleTopology X).IsSheafification
      (CategoryTheory.toSheafify (AlgebraicGeometry.Scheme.smallEtaleTopology X) P) :=
  ⟨((presheafToSheaf _ _).obj P).property, W_toSheafify _ P⟩

end CategoryTheory.GrothendieckTopology

namespace Given_c531861a

namespace GivenExample

def target : Prop :=
    ∃ (X : AlgebraicGeometry.Scheme.{0})
      (x : ↑↑(AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} X)))),
      Nonempty.{2} (AlgebraicGeometry.Scheme.EtaleNeighborhood.{0} X x)

end GivenExample

open Polynomial AlgebraicGeometry CategoryTheory

namespace GivenExample.Ex

/-- If `f' * u + f * v = 1` in `R[X]`, then `R[X]/(f)` is formally étale over `R`: a root of `f`
modulo a square-zero ideal lifts uniquely to a root of `f` (one Newton step). -/
theorem formallyEtale_adjoinRoot {R : Type u} [CommRing R] (f u v : R[X])
    (h : derivative f * u + f * v = 1) :
    Algebra.FormallyEtale R (AdjoinRoot f) := by
  refine Algebra.FormallyEtale.iff_comp_bijective.mpr fun D _ _ I hI ↦ ⟨?_, ?_⟩
  ·
    intro g₁ g₂ hg
    apply AdjoinRoot.algHom_ext
    have hmem : g₂ (AdjoinRoot.root f) - g₁ (AdjoinRoot.root f) ∈ I := by
      have := congrArg (fun φ : AdjoinRoot f →ₐ[R] D ⧸ I => φ (AdjoinRoot.root f)) hg
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at this
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, this, sub_self]
    have h1 : aeval (g₁ (AdjoinRoot.root f)) f = 0 := AdjoinRoot.aeval_algHom_eq_zero f g₁
    have h2 : aeval (g₂ (AdjoinRoot.root f)) f = 0 := AdjoinRoot.aeval_algHom_eq_zero f g₂
    generalize g₁ (AdjoinRoot.root f) = a at *
    generalize g₂ (AdjoinRoot.root f) = b at *
    have hsq : (b - a) ^ 2 = 0 := by
      have : (b - a) ^ 2 ∈ I ^ 2 := Ideal.pow_mem_pow hmem 2
      rwa [hI, Ideal.mem_bot] at this
    have h3 := Polynomial.aeval_add_of_sq_eq_zero f a (b - a) hsq
    rw [add_sub_cancel, h2, h1, zero_add] at h3
    have h4 := congrArg (aeval a) h
    simp only [map_add, map_mul, map_one, h1, zero_mul, add_zero] at h4
    have : b - a = 0 := by
      calc b - a = (aeval a (derivative f) * aeval a u) * (b - a) := by rw [h4, one_mul]
        _ = aeval a u * (aeval a (derivative f) * (b - a)) := by ring
        _ = 0 := by rw [← h3, mul_zero]
    exact (sub_eq_zero.mp this).symm
  ·
    intro g
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (g (AdjoinRoot.root f))
    have hfx : aeval x f ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk R, ← aeval_algHom_apply,
        Ideal.Quotient.mkₐ_eq_mk, hx]
      exact AdjoinRoot.aeval_algHom_eq_zero f g
    have hεI : -(aeval x f * aeval x u) ∈ I := I.neg_mem (I.mul_mem_right _ hfx)
    have hsq : (-(aeval x f * aeval x u)) ^ 2 = 0 := by
      have : (-(aeval x f * aeval x u)) ^ 2 ∈ I ^ 2 := Ideal.pow_mem_pow hεI 2
      rwa [hI, Ideal.mem_bot] at this
    have hfsq : aeval x f ^ 2 = 0 := by
      have : aeval x f ^ 2 ∈ I ^ 2 := Ideal.pow_mem_pow hfx 2
      rwa [hI, Ideal.mem_bot] at this
    have h4 := congrArg (aeval x) h
    simp only [map_add, map_mul, map_one] at h4
    have hy : eval₂ ((Algebra.ofId R D : R →ₐ[R] D) : R →+* D)
        (x + -(aeval x f * aeval x u)) f = 0 := by
      rw [Algebra.toRingHom_ofId, ← aeval_def, Polynomial.aeval_add_of_sq_eq_zero f x _ hsq]
      linear_combination (-(aeval x f)) * h4 + (aeval x v) * hfsq
    refine ⟨AdjoinRoot.liftAlgHom f (Algebra.ofId R D) (x + -(aeval x f * aeval x u)) hy, ?_⟩
    apply AdjoinRoot.algHom_ext
    rw [AlgHom.comp_apply, AdjoinRoot.liftAlgHom_root, Ideal.Quotient.mkₐ_eq_mk, map_add, hx,
      Ideal.Quotient.eq_zero_iff_mem.mpr hεI, add_zero]

/-- If `f' * u + f * v = 1` in `R[X]`, then `R[X]/(f)` is étale over `R`. -/
theorem etale_adjoinRoot {R : Type u} [CommRing R] (f u v : R[X])
    (h : derivative f * u + f * v = 1) :
    Algebra.Etale R (AdjoinRoot f) :=
  ⟨formallyEtale_adjoinRoot f u v h, inferInstance⟩

/-- If `f' * u + f * v = 1` in `R[X]`, then the ring map `R → R[X]/(f)` is étale. -/
theorem etale_of_adjoinRoot {R : Type u} [CommRing R] (f u v : R[X])
    (h : derivative f * u + f * v = 1) :
    (AdjoinRoot.of f).Etale := by
  rw [← AdjoinRoot.algebraMap_eq, RingHom.etale_algebraMap]
  exact etale_adjoinRoot f u v h

noncomputable section

/-- The polynomial `2Y - 1` over `ℤ`. -/
def invTwo : ℤ[X] := C 2 * X - 1

/-- The ring `ℤ[1/2]`, presented as `ℤ[Y]/(2Y - 1)`. -/
abbrev Z2 : Type := AdjoinRoot invTwo

/-- The element `1/2` of `ℤ[1/2]`. -/
def half : Z2 := AdjoinRoot.root invTwo

theorem invTwo_identity : derivative invTwo * X + invTwo * (-1) = 1 := by
  simp only [invTwo, derivative_sub, derivative_mul, derivative_C, derivative_X, derivative_one]
  ring

theorem two_mul_half : (2 : Z2) * half = 1 := by
  have h : AdjoinRoot.of invTwo 2 * AdjoinRoot.root invTwo = 1 := AdjoinRoot.root_isInv (2 : ℤ)
  rwa [map_ofNat] at h

/-- The polynomial `X ^ 2 + 1` over `ℤ[1/2]`. -/
def gauss : Z2[X] := X ^ 2 + 1

/-- The ring `ℤ[1/2][i]`, presented as `ℤ[1/2][X]/(X ^ 2 + 1)`. -/
abbrev Z2i : Type := AdjoinRoot gauss

theorem gauss_identity : derivative gauss * (C (-half) * X) + gauss * 1 = 1 := by
  have hC : (C (2 : Z2) : Z2[X]) * C half = 1 := by
    rw [← C_mul, two_mul_half, C_1]
  simp only [gauss, derivative_add, derivative_X_sq, derivative_one, C_neg]
  linear_combination (-(X ^ 2 : Z2[X])) * hC

/-- The structure map `ℤ → ℤ[1/2] → ℤ[1/2][i]`. -/
def structMap : ℤ →+* Z2i := (AdjoinRoot.of gauss).comp (AdjoinRoot.of invTwo)

/-- `ℤ → ℤ[1/2][i]` is étale. -/
theorem structMap_etale : structMap.Etale :=
  RingHom.Etale.stableUnderComposition _ _ (etale_of_adjoinRoot invTwo X (-1) invTwo_identity)
    (etale_of_adjoinRoot gauss (C (-half) * X) 1 gauss_identity)

/-- The base scheme `Spec ℤ`. -/
def base : Scheme.{0} := Spec (CommRingCat.of ℤ)

/-- The scheme `Spec ℤ[1/2][i]`. -/
def cover : Scheme.{0} := Spec (CommRingCat.of Z2i)

/-- The morphism `Spec ℤ[1/2][i] ⟶ Spec ℤ`. -/
def proj : cover ⟶ base := Spec.map (CommRingCat.ofHom structMap)

instance proj_etale : Etale proj :=
  HasRingHomProperty.Spec_iff.mpr structMap_etale

/-- `Spec ℤ[1/2][i]` as an étale scheme over `Spec ℤ`. -/
def coverEt : base.Etale := Scheme.Etale.mk proj

instance isDomain_zmod_five : IsDomain (ZMod 5) :=
  haveI : NoZeroDivisors (ZMod 5) := ⟨by decide⟩
  haveI : Nontrivial (ZMod 5) := ⟨⟨0, 1, by decide⟩⟩
  NoZeroDivisors.to_isDomain _

theorem isRoot_invTwo : eval₂ (Int.castRingHom (ZMod 5)) 3 invTwo = 0 := by
  simp only [invTwo, eval₂_sub, eval₂_mul, eval₂_C, eval₂_X, eval₂_one]
  decide

/-- The ring map `ℤ[1/2] → 𝔽₅`, `1/2 ↦ 3`. -/
def toF5₀ : Z2 →+* ZMod 5 := AdjoinRoot.lift (Int.castRingHom (ZMod 5)) 3 isRoot_invTwo

theorem isRoot_gauss (a : ZMod 5) (ha : a ^ 2 + 1 = 0) : eval₂ toF5₀ a gauss = 0 := by
  simpa only [gauss, eval₂_add, eval₂_pow, eval₂_X, eval₂_one] using ha

/-- The ring map `ℤ[1/2][i] → 𝔽₅`, `i ↦ a`, for a square root `a` of `-1` in `𝔽₅`. -/
def toF5 (a : ZMod 5) (ha : a ^ 2 + 1 = 0) : Z2i →+* ZMod 5 :=
  AdjoinRoot.lift toF5₀ a (isRoot_gauss a ha)

theorem toF5_root (a : ZMod 5) (ha : a ^ 2 + 1 = 0) :
    toF5 a ha (AdjoinRoot.root gauss) = a :=
  AdjoinRoot.lift_root _

theorem mem_comap_bot_iff {R S : Type} [CommRing R] [CommRing S] [IsDomain S] (φ : R →+* S)
    (r : R) : r ∈ (PrimeSpectrum.comap φ ⊥).asIdeal ↔ φ r = 0 :=
  Iff.rfl

/-- The prime `(i - 2)` of `ℤ[1/2][i]`: the kernel of `ℤ[1/2][i] → 𝔽₅`, `i ↦ 2`. -/
def p₂ : PrimeSpectrum Z2i := PrimeSpectrum.comap (toF5 2 (by decide)) ⊥

/-- The prime `(i + 2)` of `ℤ[1/2][i]`: the kernel of `ℤ[1/2][i] → 𝔽₅`, `i ↦ 3`. -/
def p₃ : PrimeSpectrum Z2i := PrimeSpectrum.comap (toF5 3 (by decide)) ⊥

/-- The prime `(5)` of `ℤ`: the kernel of `ℤ → 𝔽₅`. -/
def p₅ : PrimeSpectrum ℤ := PrimeSpectrum.comap (Int.castRingHom (ZMod 5)) ⊥

theorem p₅_asIdeal : p₅.asIdeal = Ideal.span {5} := by
  ext n
  rw [p₅, mem_comap_bot_iff, Ideal.mem_span_singleton, eq_intCast,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  rfl

theorem p₂_ne_p₃ : p₂ ≠ p₃ := by
  intro h
  have h1 : AdjoinRoot.root gauss - 2 ∈ p₂.asIdeal := by
    rw [p₂, mem_comap_bot_iff, map_sub, toF5_root, map_ofNat, sub_self]
  rw [h, p₃, mem_comap_bot_iff, map_sub, toF5_root, map_ofNat] at h1
  exact absurd h1 (by decide)

theorem p₅_ne_bot : p₅ ≠ ⊥ := by
  intro h
  have h1 : (5 : ℤ) ∈ p₅.asIdeal := by
    rw [p₅_asIdeal]
    exact Ideal.mem_span_singleton_self 5
  rw [h, PrimeSpectrum.asIdeal_bot, Ideal.mem_bot] at h1
  exact absurd h1 (by decide)

/-- Both primes `(i - 2)` and `(i + 2)` of `ℤ[1/2][i]` lie over the prime `(5)` of `ℤ`. -/
theorem comap_structMap (a : ZMod 5) (ha : a ^ 2 + 1 = 0) :
    PrimeSpectrum.comap structMap (PrimeSpectrum.comap (toF5 a ha) ⊥) = p₅ := by
  rw [← PrimeSpectrum.comap_comp_apply]
  exact congrArg (fun φ => PrimeSpectrum.comap φ ⊥) (RingHom.ext_int _ _)

/-- The point `(i - 2)` of `Spec ℤ[1/2][i]`. -/
def pt : coverEt.left := p₂

/-- The point `(5)` of `Spec ℤ`. -/
def x : base := p₅

theorem hom_pt : coverEt.hom pt = x :=
  comap_structMap 2 _

/-- The étale neighbourhood `(Spec ℤ[1/2][i], (i - 2))` of the point `(5)` of `Spec ℤ`. -/
def nbhd : Scheme.EtaleNeighborhood base x := ⟨coverEt, pt, hom_pt⟩

/-- The carrier of the scheme `Spec ℤ` has two distinct points: `(5)` and `(0)`. -/
theorem base_two_points : ∃ a b : base, a ≠ b :=
  ⟨p₅, (⊥ : PrimeSpectrum ℤ), p₅_ne_bot⟩

/-- The carrier of the étale neighbourhood `Spec ℤ[1/2][i]` has two distinct points, `(i - 2)`
and `(i + 2)`, and both of them lie over `x = (5)`. -/
theorem cover_two_points :
    ∃ a b : nbhd.U.left, a ≠ b ∧ nbhd.U.hom a = x ∧ nbhd.U.hom b = x :=
  ⟨p₂, p₃, p₂_ne_p₃, comap_structMap 2 _, comap_structMap 3 _⟩

/-- The étale map `Spec ℤ[1/2][i] ⟶ Spec ℤ` is not injective on points. -/
theorem proj_not_injective : ¬ Function.Injective (fun a : nbhd.U.left => nbhd.U.hom a) :=
  fun h => p₂_ne_p₃ (h ((comap_structMap 2 _).trans (comap_structMap 3 _).symm))

/-- In particular it is not an open immersion: this is not a Zariski neighbourhood. -/
theorem proj_not_isOpenImmersion : ¬ IsOpenImmersion proj :=
  fun _ => proj_not_injective proj.isOpenEmbedding.injective

end

end GivenExample.Ex

namespace GivenExample

/-- The structure `AlgebraicGeometry.Scheme.EtaleNeighborhood` has a term: the étale neighbourhood
`(Spec ℤ[1/2][i], (i - 2))` of the point `(5)` of `Spec ℤ`. -/
theorem solution : GivenExample.target := ⟨Ex.base, Ex.x, ⟨Ex.nbhd⟩⟩

end GivenExample

/-- An explicit witness for `EtaleNeighborhood`, extracted from the proof term of
`GivenExample.solution` above and written out as a closed term. -/
theorem example_EtaleNeighborhood : Nonempty (GivenExample.Ex.base.EtaleNeighborhood GivenExample.Ex.x) :=
  Nonempty.intro GivenExample.Ex.nbhd

end Given_c531861a

