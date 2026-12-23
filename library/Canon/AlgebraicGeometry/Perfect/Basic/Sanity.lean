import Canon.AlgebraicGeometry.Perfect.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.FieldTheory.Perfect
import Mathlib.CategoryTheory.Filtered.Connected
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Canon.AlgebraicGeometry.FunctorOfPoints.Frobenius.Relative

universe u

open CategoryTheory Limits MonObj

namespace AlgebraicGeometry

variable (p : ℕ) [hp : Fact p.Prime]

/-- Conjugating `a ↦ aⁿ` by a ring isomorphism. -/
theorem bijective_pow_congr {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B) (n : ℕ) :
    Function.Bijective (fun a : A => a ^ n) ↔ Function.Bijective (fun b : B => b ^ n) := by
  have : (fun b : B => b ^ n) = e ∘ (fun a : A => a ^ n) ∘ e.symm := by
    funext b; simp
  rw [this, EquivLike.comp_bijective, EquivLike.bijective_comp]

/-- On a perfect scheme `s ↦ sᵖ` is bijective on every ring of sections. -/
theorem Scheme.IsPerfect.bijective_pow {X : Scheme.{u}} (hX : X.IsPerfect p) (U : X.Opens) :
    Function.Bijective fun s : Γ(X, U) => s ^ p := by
  obtain ⟨h, hF⟩ := hX
  exact (ConcreteCategory.isIso_iff_bijective ((X.absoluteFrobenius p h).app U)).1 inferInstance

/-- A scheme of characteristic `p` on which `s ↦ sᵖ` is bijective on every ring of
sections is perfect. -/
theorem Scheme.isPerfect_of_bijective_pow {X : Scheme.{u}} (h : (p : Γ(X, ⊤)) = 0)
    (H : ∀ U : X.Opens, Function.Bijective fun s : Γ(X, U) => s ^ p) : X.IsPerfect p := by
  refine ⟨h, ?_⟩
  let f := X.absoluteFrobenius p h
  have : IsIso f.toPshHom.base := by change IsIso (𝟙 _); infer_instance
  have : ∀ U, IsIso (f.toPshHom.c.app U) := fun U =>
    (ConcreteCategory.isIso_iff_bijective _).2 (H U.unop)
  have : IsIso f.toPshHom.c := NatIso.isIso_of_isIso_app _
  have : IsIso f.toPshHom := PresheafedSpace.isIso_of_components _
  exact @isIso_of_reflects_iso _ _ _ _ _ _ f (Scheme.forgetToLocallyRingedSpace ⋙
    LocallyRingedSpace.forgetToSheafedSpace ⋙ SheafedSpace.forgetToPresheafedSpace) this _

/-- The absolute Frobenius commutes with every morphism of schemes of characteristic `p`.
-/
theorem absoluteFrobenius_comp {X Y : Scheme.{u}} (g : Y ⟶ X) (hX : (p : Γ(X, ⊤)) = 0)
    (hY : (p : Γ(Y, ⊤)) = 0) :
    Y.absoluteFrobenius p hY ≫ g = g ≫ X.absoluteFrobenius p hX := by
  refine Scheme.Hom.ext rfl fun U => ?_
  ext s
  change (Y.presheaf.map (𝟙 _)) (g.app U s ^ p) = g.app U (s ^ p)
  rw [map_pow, map_pow, Y.presheaf.map_id]
  rfl

/-- `Spec k` of a perfect field `k` of characteristic `p` is a perfect scheme. -/
theorem isPerfect_spec_of_perfectRing (k : Type u) [Field k] [CharP k p] [PerfectRing k p] :
    (Spec (.of k)).IsPerfect p := by
  have e := (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv
  refine Scheme.isPerfect_of_bijective_pow p
    (by
      have h0 := congrArg e.symm (CharP.cast_eq_zero k p)
      simp only [map_natCast, map_zero] at h0
      exact h0) fun U => ?_
  by_cases hU : U = ⊥
  · subst hU
    exact ⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨b, Subsingleton.elim _ _⟩⟩
  · have hT : U = ⊤ := by
      obtain ⟨x, hx⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty U).1 hU
      refine eq_top_iff.2 fun y _ => ?_
      have hxy : x = y := Subsingleton.elim (α := PrimeSpectrum k) x y
      exact hxy ▸ hx
    subst hT
    exact (bijective_pow_congr e.symm p).1 (PerfectRing.bijective_frobenius (R := k) (p := p))

/-- Degenerate case: the empty scheme is perfect. -/
theorem isPerfect_empty : (∅ : Scheme.{u}).IsPerfect p :=
  Scheme.isPerfect_of_bijective_pow p (Subsingleton.elim _ _) fun _ =>
    ⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨b, Subsingleton.elim _ _⟩⟩

/-- Non-instance: `Spec 𝔽_p[t]` is not perfect, because `t` has no `p`-th root in `𝔽_p[t]`. -/
theorem not_isPerfect_spec_polynomial : ¬ (Spec (.of (Polynomial (ZMod p)))).IsPerfect p := by
  intro hX
  have e := (Scheme.ΓSpecIso (.of (Polynomial (ZMod p)))).commRingCatIsoToRingEquiv
  obtain ⟨q, hq⟩ : ∃ q : Polynomial (ZMod p), q ^ p = Polynomial.X :=
    ((bijective_pow_congr e p).1 (hX.bijective_pow p ⊤)).2 Polynomial.X
  have hd := congrArg Polynomial.natDegree hq
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_X] at hd
  exact hp.out.not_dvd_one ⟨_, hd.symm⟩

/-- Non-instance: `Spec ℤ` is not perfect, because it is not of characteristic `p`. -/
theorem not_isPerfect_spec_int : ¬ (Spec (.of ℤ)).IsPerfect p := by
  rintro ⟨h, -⟩
  have e := (Scheme.ΓSpecIso (.of ℤ)).commRingCatIsoToRingEquiv
  have h1 := congrArg e h
  rw [map_natCast, map_zero] at h1
  have h2 : ((p : ℕ) : ℤ) = 0 := h1
  exact hp.out.ne_zero (by exact_mod_cast h2)

/-- A perfect scheme is its own perfection (`X^pf ≅ X` through `𝟙 X`). -/
theorem isPerfection_id {X : Scheme.{u}} (hX : X.IsPerfect p) : Scheme.IsPerfection p (𝟙 X) :=
  ⟨hX, fun _ _ => by simp only [Category.comp_id]; exact Function.bijective_id⟩

/-- Non-instance: `𝟙 : Spec 𝔽_p[t] ⟶ Spec 𝔽_p[t]` is not a perfection, because the source is not
perfect. -/
theorem not_isPerfection_id_polynomial :
    ¬ Scheme.IsPerfection p (𝟙 (Spec (.of (Polynomial (ZMod p))))) :=
  fun h => not_isPerfect_spec_polynomial p h.1

/-- Non-instance: `∅ ⟶ Spec k` is not the perfection of `Spec k` for a perfect field `k`, although
`∅` is perfect and the map is injective on `Y`-points: `𝟙 (Spec k)` does not factor through
`∅`. -/
theorem not_isPerfection_empty (k : Type u) [Field k] [CharP k p] [PerfectRing k p] :
    ¬ Scheme.IsPerfection p (Scheme.emptyTo (Spec (.of k))) := by
  intro h
  obtain ⟨g, -⟩ := (h.2 _ (isPerfect_spec_of_perfectRing p k)).2 (𝟙 _)
  have x : Spec (.of k) := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum k)
  exact isEmptyElim (g x)

section Twist

variable {S : Scheme.{u}} (h : (p : Γ(S, ⊤)) = 0)

/-- Characterisation: the absolute Frobenius `F_X` is an `S`-morphism `X' ⟶ X`
(`F_X ∘ π = F_S ∘ π` with `π' = F_S ∘ π` the structure map of `X'`). -/
theorem absoluteFrobenius_comp_hom_frobeniusInvTwist (X : Over S)
    (hX : (p : Γ(X.left, ⊤)) = 0) :
    X.left.absoluteFrobenius p hX ≫ X.hom = (frobeniusInvTwist p h X).hom :=
  absoluteFrobenius_comp p X.hom h hX

/-- Characterisation: for a perfect scheme `X` over `S`, the absolute Frobenius is an isomorphism
of `S`-schemes `X' ≅ X` (`X^(1/p) ≅ X`). -/
theorem nonempty_iso_frobeniusInvTwist (X : Over S) (hX : X.left.IsPerfect p) :
    Nonempty (frobeniusInvTwist p h X ≅ X) := by
  obtain ⟨hX0, hF⟩ := hX
  let f : frobeniusInvTwist p h X ⟶ X :=
    Over.homMk (X.left.absoluteFrobenius p hX0)
      (absoluteFrobenius_comp_hom_frobeniusInvTwist p h X hX0)
  have : IsIso ((Over.forget S).map f) := hF
  exact ⟨@asIso _ _ _ _ f (isIso_of_reflects_iso f (Over.forget S))⟩

end Twist

/-- `Spec k` over itself is a perfect algebraic `k`-scheme for a perfect field `k`, so it
is an object of the perfect site. -/
theorem isPerfectAlgebraic_self (k : Type u) [Field k] [CharP k p] [PerfectRing k p] :
    Scheme.IsPerfectAlgebraic p k (Over.mk (𝟙 (Spec (.of k)))) :=
  ⟨Over.mk (𝟙 _), 𝟙 _, show LocallyOfFiniteType (𝟙 _) from inferInstance,
    show QuasiCompact (𝟙 _) from inferInstance,
    isPerfection_id p (isPerfect_spec_of_perfectRing p k)⟩

/-- For a perfect field `k` the perfect site has an object, `Spec k` itself. -/
theorem nonempty_perfectSite (k : Type u) [Field k] [CharP k p] [PerfectRing k p] :
    Nonempty (PerfectSite p k) :=
  ⟨⟨Over.mk (𝟙 (Spec (.of k))), isPerfectAlgebraic_self p k⟩⟩

/-- Degenerate case: the empty `k`-scheme is perfect algebraic, the perfection of `∅` itself. -/
theorem isPerfectAlgebraic_empty (k : Type u) [Field k] :
    Scheme.IsPerfectAlgebraic p k (Over.mk (Scheme.emptyTo (Spec (.of k)))) :=
  ⟨Over.mk (Scheme.emptyTo _), 𝟙 _, show LocallyOfFiniteType (Scheme.emptyTo _) from inferInstance,
    show QuasiCompact (Scheme.emptyTo _) from inferInstance, isPerfection_id p (isPerfect_empty p)⟩

/-- Non-instance: the affine line `Spec 𝔽_p[t]` over `𝔽_p` is of finite type but is not a perfect
algebraic `𝔽_p`-scheme (it is not perfect). -/
theorem not_isPerfectAlgebraic_polynomial :
    ¬ Scheme.IsPerfectAlgebraic p (ZMod p) (Over.mk (Spec.map (CommRingCat.ofHom
      (algebraMap (ZMod p) (Polynomial (ZMod p)))))) := by
  rintro ⟨Y, ε, -, -, hε⟩
  exact not_isPerfect_spec_polynomial p hε.1

/-- Characterisation: a jointly surjective étale family with one member covers in the perfect
site. -/
theorem generate_singleton_mem_topology (k : Type u) [Field k] {X Y : PerfectSite p k}
    (f : X ⟶ Y) (hf : Etale ((ObjectProperty.ι _ ⋙ Over.forget _).map f))
    (hs : Function.Surjective ((ObjectProperty.ι _ ⋙ Over.forget _).map f).base) :
    Sieve.generate (Presieve.singleton f) ∈ PerfectSite.topology p k Y := by
  refine Precoverage.generate_mem_toGrothendieck ?_
  rw [Precoverage.mem_comap_iff, Presieve.map_singleton]
  exact (Scheme.singleton_mem_precoverage_iff (P := @Etale) _).2 ⟨hs, hf⟩

/-- Characterisation: a jointly surjective family of étale morphisms covers in the perfect site. -/
theorem generate_ofArrows_mem_topology (k : Type u) [Field k] {Y : PerfectSite p k} {J : Type u}
    (X : J → PerfectSite p k) (f : ∀ i, X i ⟶ Y)
    (hf : ∀ i, Etale ((ObjectProperty.ι _ ⋙ Over.forget _).map (f i)))
    (hs : ∀ y, ∃ i, y ∈ Set.range ((ObjectProperty.ι _ ⋙ Over.forget _).map (f i)).base) :
    Sieve.generate (Presieve.ofArrows X f) ∈ PerfectSite.topology p k Y := by
  refine Precoverage.generate_mem_toGrothendieck ?_
  rw [Precoverage.mem_comap_iff, Presieve.map_ofArrows]
  exact (Scheme.ofArrows_mem_precoverage_iff (P := @Etale)).2 ⟨hs, hf⟩

variable (k : Type u) [Field k]

/-- Degenerate case: a sheaf in `S(p^0)` is a zero object (`𝟙 F = 0`). -/
theorem TorsionSheaf.id_eq_zero (F : PerfectSite.TorsionSheaf p k 0) : 𝟙 F.obj = 0 := by
  simpa using F.property

/-- Characterisation: `S(p^n) ⊆ S(p^(n+1))`. -/
theorem TorsionSheaf.succ (n : ℕ) (F : PerfectSite.TorsionSheaf p k n) :
    (p ^ (n + 1) : ℕ) • 𝟙 F.obj = 0 := by
  rw [pow_succ', mul_smul, F.property, smul_zero]

/-- Degenerate case: an object of `M_0` is the trivial group (`𝟙 G = 1`). -/
theorem FiniteTorsion.id_eq_one (G : GroupScheme.FiniteTorsion p k 0) : 𝟙 G.obj.X = 1 := by
  simpa using G.property.2

/-- Characterisation: `M_n ⊆ M_(n+1)`. -/
theorem FiniteTorsion.succ (n : ℕ) (G : GroupScheme.FiniteTorsion p k n) :
    𝟙 G.obj.X ^ (p ^ (n + 1)) = 1 := by
  rw [pow_succ, pow_mul, G.property.2, one_pow]

/-- Characterisation: the group schemes in `M_n` are quasi-compact over `k` (finite morphisms are
affine). The constant group scheme on an infinite `𝔽_p`-vector space is killed by `p` and is not
quasi-compact, so finiteness is not implied by the torsion condition. -/
theorem FiniteTorsion.quasiCompact (n : ℕ) (G : GroupScheme.FiniteTorsion p k n) :
    QuasiCompact G.obj.X.hom := by
  have := G.property.1
  infer_instance

/-- Degenerate case: an object of `Q_0` is the trivial group (`𝟙 G = 1`). -/
theorem PerfectProAlgebraicTorsion.id_eq_one (G : GroupScheme.PerfectProAlgebraicTorsion p k 0) :
    𝟙 G.obj.X = 1 := by
  simpa using G.property.2

/-- The constant cone over the one-object category is a limit. -/
def isLimitPUnit {C : Type*} [Category C] (G : C) :
    IsLimit (Cone.mk G (𝟙 ((Functor.const (Discrete PUnit.{u + 1})).obj G))) where
  lift s := s.π.app ⟨⟨⟩⟩
  fac s j := by obtain ⟨⟨⟩⟩ := j; simp
  uniq s m hm := by simpa using hm ⟨⟨⟩⟩

/-- Characterisation: a perfect algebraic commutative group killed by `p^n` lies in `Q_n`
(algebraic groups are pro-algebraic, through the one-object diagram). -/
theorem PerfectProAlgebraicTorsion.of_isPerfectAlgebraic (n : ℕ)
    (G : CommGrp (Over (Spec (.of k)))) (hG : Scheme.IsPerfectAlgebraic p k G.X)
    (hn : 𝟙 G.X ^ (p ^ n) = 1) :
    ∃ G' : GroupScheme.PerfectProAlgebraicTorsion p k n, G'.obj = G :=
  ⟨⟨G, ⟨Discrete PUnit.{u + 1}, inferInstance, inferInstance, (Functor.const _).obj G, 𝟙 _,
    fun _ => hG,
    ⟨(isLimitPUnit G.X).ofIsoLimit (Cone.ext (Iso.refl _) fun _ => by simp; rfl)⟩⟩, hn⟩, rfl⟩

/-- Characterisation: an object of `Q_n` has characteristic `p` (it maps to a perfect algebraic
group of its diagram, which is nonempty because it is cofiltered). False when the pro-algebraic
condition is dropped: for `k = ℚ` the trivial group is killed by `p^n`, and `p ≠ 0` in `ℚ`. -/
theorem PerfectProAlgebraicTorsion.natCast_eq_zero (n : ℕ)
    (G : GroupScheme.PerfectProAlgebraicTorsion p k n) : (p : Γ(G.obj.X.left, ⊤)) = 0 := by
  obtain ⟨⟨I, _, _, D, π, hD, -⟩, -⟩ := G.property
  obtain ⟨i⟩ := IsCofiltered.nonempty (C := I)
  obtain ⟨Y, ε, -, -, ⟨h, -⟩, -⟩ := hD i
  have := congrArg (π.app i).hom.hom.hom.left.appTop.hom h
  rwa [map_natCast, map_zero] at this

/-- Characterisation: the underlying scheme of an object of `Q_n` is perfect (a cofiltered limit of
perfect schemes is perfect). False when the pro-algebraic condition is dropped: `α_p` over `𝔽_p` is
killed by `p` and is not perfect. The limit cone of `k`-schemes is a limit cone of schemes (the
diagram is connected), and the inverse of `F_G` is the lift of the `π_i ≫ F_{D_i}⁻¹`. -/
theorem PerfectProAlgebraicTorsion.isPerfect (n : ℕ)
    (G : GroupScheme.PerfectProAlgebraicTorsion p k n) : G.obj.X.left.IsPerfect p := by
  have h0 := PerfectProAlgebraicTorsion.natCast_eq_zero p k n G
  obtain ⟨⟨I, _, _, D, π, hD, ⟨hl⟩⟩, -⟩ := G.property
  have : IsConnected I := IsCofiltered.isConnected I
  let K := (D ⋙ CommGrp.forget _) ⋙ Over.forget _
  let c : Cone K := (Over.forget _).mapCone ((CommGrp.forget _).mapCone (Cone.mk G.obj π))
  have hc : IsLimit c := isLimitOfPreserves (Over.forget _) hl
  have hX : ∀ i, (K.obj i).IsPerfect p := fun i => by
    obtain ⟨Y, ε, -, -, hε⟩ := hD i
    exact hε.1
  choose hi hF using hX
  have key : ∀ {i j : I} (u : i ⟶ j), inv ((K.obj i).absoluteFrobenius p (hi i)) ≫ K.map u =
      K.map u ≫ inv ((K.obj j).absoluteFrobenius p (hi j)) := fun u => by
    rw [IsIso.inv_comp_eq, ← Category.assoc, absoluteFrobenius_comp p _ (hi _) (hi _),
      Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  let s : Cone K :=
    { pt := c.pt
      π :=
        { app := fun i => c.π.app i ≫ inv ((K.obj i).absoluteFrobenius p (hi i))
          naturality := fun i j u => by
            refine (Category.id_comp _).trans ?_
            rw [Category.assoc, key, ← Category.assoc, c.w] } }
  have hs : ∀ j, hc.lift s ≫ c.π.app j =
      c.π.app j ≫ inv ((K.obj j).absoluteFrobenius p (hi j)) := hc.fac s
  have hL : (p : Γ(c.pt, ⊤)) = 0 := h0
  have hπ : ∀ j, c.pt.absoluteFrobenius p hL ≫ c.π.app j =
      c.π.app j ≫ (K.obj j).absoluteFrobenius p (hi j) := fun j =>
    absoluteFrobenius_comp p (c.π.app j) (hi j) hL
  have : IsIso (c.pt.absoluteFrobenius p hL) := by
    refine ⟨hc.lift s, hc.hom_ext fun j => ?_, hc.hom_ext fun j => ?_⟩
    · rw [Category.assoc, hs, ← Category.assoc, hπ, Category.assoc, IsIso.hom_inv_id,
        Category.comp_id, Category.id_comp]
    · rw [Category.assoc, hπ, ← Category.assoc, hs, Category.assoc, IsIso.inv_hom_id,
        Category.comp_id, Category.id_comp]
  exact ⟨h0, this⟩

section TwistBridge

variable {S : Scheme.{u}} (h : (p : Γ(S, ⊤)) = 0)

/-- Characterisation: over a base `S` with `F_S` an isomorphism, the Frobenius twist of `X'`
(`Scheme.Hom.frobeniusTwist` of `Canon.AlgebraicGeometry.FunctorOfPoints.Frobenius.Relative`)
is `X` again: the first projection `e : X'^(p) ≅ X` carries the structure map of `X'^(p)` to
that of `X`, and the relative Frobenius `F_{X'/S}` followed by `e` is the absolute Frobenius
`F_X`. This pins the docstring of `frobeniusInvTwist`: for perfect `S` the relative Frobenius
`X^(1/p) → X` becomes `F_X : X' ⟶ X`.
Catalogue: nt-not-x-and-the-identification-with-x-1-p. -/
theorem exists_iso_frobeniusTwist_frobeniusInvTwist (X : Over S)
    (hX : (p : Γ(X.left, ⊤)) = 0) (hS : IsIso (S.absoluteFrobenius p h)) :
    ∃ e : ((frobeniusInvTwist p h X).hom.frobeniusTwist p h).left ≅ X.left,
      e.hom ≫ X.hom = ((frobeniusInvTwist p h X).hom.frobeniusTwist p h).hom ∧
        (frobeniusInvTwist p h X).hom.relativeFrobenius p h ≫ e.hom =
          X.left.absoluteFrobenius p hX := by
  refine ⟨@asIso _ _ _ _ (pullback.fst _ _)
    ((IsPullback.of_hasPullback _ _).isIso_fst_of_isIso hS), ?_, pullback.lift_fst _ _ _⟩
  rw [← cancel_mono (S.absoluteFrobenius p h)]
  exact (Category.assoc _ _ _).trans pullback.condition

end TwistBridge

end AlgebraicGeometry
