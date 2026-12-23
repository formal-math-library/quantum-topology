import Canon.AlgebraicGeometry.IndScheme.JetScheme
import Canon.AlgebraicGeometry.AffineGrassmannian.LoopGroup
import Canon.Lemmas.AlgebraicGeometry.DiscConnection
import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.Algebra.Lie.OfAssociative

noncomputable section

universe u

open CategoryTheory HopfAlgebra Coalgebra
open scoped TensorProduct PowerSeries

namespace AlgebraicGeometry

section Disc

variable (k : Type u) [CommRing k]

/-- `R ↦ R((t))` on commutative `k`-algebras: the ring of the punctured disc `Spec R((t))`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §2.2.2, unnumbered.
Catalogue: rt-con-loop-space. -/
def loopAlgebraFunctor : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k where
  obj R := .of k (LaurentSeries R)
  map φ := CommAlgCat.ofHom (LaurentSeries.mapAlgHom φ.hom)
  map_id _ := CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)
  map_comp _ _ := CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)

/-- The formal loop space `X_F` of a prestack `X` over `k`: `X_F(R) = X(R((t)))`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §2.2.2, unnumbered.
Catalogue: rt-con-loop-space. -/
abbrev formalLoopSpace (X : CommAlgCat.{u} k ⥤ Type u) : CommAlgCat.{u} k ⥤ Type u :=
  loopAlgebraFunctor k ⋙ X

/-- The inclusion `R⟦t⟧ ⊆ R((t))`, natural in `R`.
See more: beilinson-drinfeld-hitchin, Example 7.11.2(iv).
See more: agkrrv-restricted-variation, §20.8.1, unnumbered.
Catalogue: rt-con-arc-space-loop-space. -/
def arcToLoopAlgebra : arcAlgebraFunctor k ⟶ loopAlgebraFunctor k where
  app R := CommAlgCat.ofHom (LaurentSeries.ofPowerSeriesAlgHom k R)
  naturality R R' φ := CommAlgCat.hom_ext (AlgHom.ext fun (f : PowerSeries R) =>
    HahnSeries.ext (funext fun n => by
    change (HahnSeries.ofPowerSeries ℤ R' (PowerSeries.map φ.hom.toRingHom f)).coeff n =
      φ.hom ((HahnSeries.ofPowerSeries ℤ R f).coeff n)
    rw [PowerSeries.coeff_coe, PowerSeries.coeff_coe]
    split_ifs <;> simp only [map_zero, PowerSeries.coeff_map, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]))

/-- `Y(O) ⊆ Y(K)`: the arc space `Y(O)(R) = Y(R⟦t⟧)` (upstream's `jetScheme k Y`) maps to the
loop space `Y(K)(R) = Y(R((t)))` of a space `Y`, along `R⟦t⟧ ⊆ R((t))`.
See more: beilinson-drinfeld-hitchin, Example 7.11.2(iv).
See more: agkrrv-restricted-variation, §20.8.1, unnumbered.
Catalogue: rt-con-arc-space-loop-space. -/
def arcToLoopSpace (Y : CommAlgCat.{u} k ⥤ Type u) :
    arcAlgebraFunctor k ⋙ Y ⟶ loopAlgebraFunctor k ⋙ Y :=
  Functor.whiskerRight (arcToLoopAlgebra k) Y

/-- `R ↦ R⟦t⟧` from `k`-algebras to `O = k⟦t⟧`-algebras, `O → R⟦t⟧` coefficientwise (`t ↦ t`).
See more: zhu-intro-affine-grassmannians, Definition 1.3.1.
Catalogue: rt-def-arc-space-4. -/
def arcAlgebraFunctorOver : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k⟦X⟧ where
  obj R := .of k⟦X⟧ R⟦X⟧
  map {R R'} φ := CommAlgCat.ofHom (show R⟦X⟧ →ₐ[k⟦X⟧] R'⟦X⟧ from
    { PowerSeries.map φ.hom.toRingHom with
      commutes' := fun c => PowerSeries.ext fun n => by
        change PowerSeries.coeff n (PowerSeries.map _ (PowerSeries.map (algebraMap k R) c)) =
          PowerSeries.coeff n (PowerSeries.map (algebraMap k R') c)
        simp only [PowerSeries.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          AlgHom.commutes] })
  map_id _ := CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)
  map_comp _ _ := CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)

/-- Zhu's arc space (positive loop space) of a presheaf `Y` over `O = k⟦t⟧`: `L⁺Y(R) = Y(R⟦t⟧)`.
For `Y` over `k`, `L⁺(Y ⊗_k O)` is upstream's `jetScheme k Y`.
See more: zhu-intro-affine-grassmannians, Definition 1.3.1.
Catalogue: rt-def-arc-space-4. -/
abbrev arcSpaceOver (Y : CommAlgCat.{u} k⟦X⟧ ⥤ Type u) : CommAlgCat.{u} k ⥤ Type u :=
  arcAlgebraFunctorOver k ⋙ Y

/-- `R ↦ R((t))` from `k`-algebras to `F = k((t))`-algebras, `F → R((t))` coefficientwise.
See more: zhu-intro-affine-grassmannians, Definition 1.3.1.
Catalogue: rt-def-loop-space-5. -/
def loopAlgebraFunctorOver : CommAlgCat.{u} k ⥤ CommAlgCat.{u} (LaurentSeries k) where
  obj R := letI := (LaurentSeries.baseChangeAlgHom k R).toRingHom.toAlgebra; .of _ (LaurentSeries R)
  map {R R'} φ :=
    letI := (LaurentSeries.baseChangeAlgHom k R).toRingHom.toAlgebra
    letI := (LaurentSeries.baseChangeAlgHom k R').toRingHom.toAlgebra
    CommAlgCat.ofHom (show LaurentSeries R →ₐ[LaurentSeries k] LaurentSeries R' from
      { (LaurentSeries.mapAlgHom φ.hom).toRingHom with
        commutes' := fun c => HahnSeries.ext (funext fun n => φ.hom.commutes (c.coeff n)) })
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Zhu's loop space of a presheaf `Y` over `F = k((t))`: `LY(R) = Y(R((t)))`. For `Y` over `k`,
`L(Y ⊗_k F)` is `formalLoopSpace k Y`.
See more: zhu-intro-affine-grassmannians, Definition 1.3.1.
Catalogue: rt-def-loop-space-5. -/
abbrev loopSpaceOver (Y : CommAlgCat.{u} (LaurentSeries k) ⥤ Type u) : CommAlgCat.{u} k ⥤ Type u :=
  loopAlgebraFunctorOver k ⋙ Y

end Disc

section Curve

variable (k B : Type u) [CommRing k] [CommRing B] [Algebra k B] (A : Type u) [CommRing A]
  [Algebra B A] {R : Type u} [CommRing R] [Algebra k R] {I : Type*} [Fintype I]

/-- The fibre at `x : Spec R → Σ ⊇ Spec B` of the loop space `LX_Σ` of `Y = Spec A`, affine over
`Σ`: the `Σ`-maps `D_x^* → Y`. The arcs `LX_{+,Σ}` at `x` are upstream's `JetSchemePoints`.
It is the source's loop fibre only where upstream `poleSubmonoid` gives `K_x`: Zariski locally on
`R`, curves only.
See more: ben-zvi-sakellaridis-venkatesh-relative, §16.1.1, unnumbered.
Catalogue: rt-con-loop-space-arc-space. -/
abbrev MeromorphicJetPoints (x : B →ₐ[k] R) := A →ₐ[B] MeromorphicJets.PuncturedDisc x

variable {k B A} in
/-- `LX_{+,Σ} ⊆ LX_Σ` at `x`: an arc `A → O(D_x)` is a loop through `O(D_x) → K_x`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §16.1.1, unnumbered.
Catalogue: rt-con-loop-space-arc-space. -/
def JetSchemePoints.toMeromorphicJetPoints (x : B →ₐ[k] R) (f : JetSchemePoints k B A x) :
    MeromorphicJetPoints k B A x :=
  (IsScalarTower.toAlgHom B _ _).comp f

/-- GLC's loop space `L(Y)` at `x_I : I → X(R)`, for `Y = Spec A` affine over `X ⊇ Spec B`: the
`X`-maps `D_x^× → Y`. (`L⁺(Y)` at `x` is upstream's `jets`, for affine `Y` the maps `D_x → Y`.)
`O(D_x^×)` is upstream's `MultiPuncturedDisc`, which inverts the elements dividing a power of the
ideal `J` of the graphs: it is the source's ring of functions on the complement of the graphs
(§B.5.6's `colim_m lim_n`) only where `J` is principal on `D_x`, i.e. Zariski locally on `R`, and
then it is `O(D_x)[1/g₀]` for a generator `g₀`; elsewhere it may invert too little (see upstream
`poleSubmonoid`). One affine
chart `Spec B` of `X` only. The `x_i` are given as `R`-points: the source fixes lifts
`x̃_i : S → X` of the maps `x_i : S_red → X`. For `I = ∅`, `J` is the unit ideal, the disc is the
zero ring and `L(Y)` is a point (the source's `Ran` has nonempty index sets).
See more: glc-ii-kac-moody-fle, §B.5.5.
Catalogue: rt-def-loop-space-4. -/
abbrev MultiMeromorphicJetPoints (x : I → B →ₐ[k] R) :=
  A →ₐ[B] MeromorphicJets.MultiPuncturedDisc x

variable {k B} in
/-- For `f : I → J`, the elements of `D_{x_J}` dividing a power of the ideal of the graphs of the
`x_{f i}`: inverting them punctures `D_{x_J}` at the points indexed by the image of `f` only.
See more: ben-zvi-sakellaridis-venkatesh-relative, §16.1.1, unnumbered, cf. [Ras17b, Section 2.10].
Catalogue: rt-con-hybrid-loop-arc-ind-scheme-lx-j-j-i. -/
def MeromorphicJets.hybridPoleSubmonoid {J : Type*} [Fintype J] (f : I → J)
    (x : J → B →ₐ[k] R) : Submonoid (MeromorphicJets.MultiFormalDisc x) where
  carrier := {g | ∃ n : ℕ, (MeromorphicJets.multiGraphIdeal (x ∘ f)).map
    (algebraMap (B ⊗[k] R) (MeromorphicJets.MultiFormalDisc x)) ^ n ≤ Ideal.span {g}}
  one_mem' := ⟨0, by simp only [pow_zero, Ideal.span_singleton_one, Ideal.one_eq_top, le_top]⟩
  mul_mem' := by
    rintro a b ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨m + n, by
      rw [pow_add, ← Ideal.span_singleton_mul_span_singleton]; exact Ideal.mul_mono hm hn⟩

/-- The hybrid space `LX^{Σ^J,+:Σ^{J∖I}}` at `x_J`, `f : I → J`: the maps `Spec` of
`O(D_{x_J})[1/D] → Y`, `D` the divisor of the `x_{f i}`: loops at the `x_{f i}`, arcs elsewhere.
`O(D_{x_J})[1/D]` is the localization at `hybridPoleSubmonoid`: the source's ring of functions on
the complement of `D` only where the image `𝔡` of the ideal of `D` is principal on `D_{x_J}`
(Zariski locally on `R`), and then it is `O(D_{x_J})[1/g₀]` for a generator `g₀`. Not claimed:
functoriality in `R`, the map to `Σ^J`, the two legs of the unitality correspondence, the
ind-scheme claim.
See more: ben-zvi-sakellaridis-venkatesh-relative, §16.1.1, unnumbered, cf. [Ras17b, Section 2.10].
Catalogue: rt-con-hybrid-loop-arc-ind-scheme-lx-j-j-i. -/
abbrev HybridJetPoints {J : Type*} [Fintype J] (f : I → J) (x : J → B →ₐ[k] R) :=
  A →ₐ[B] Localization (MeromorphicJets.hybridPoleSubmonoid f x)

variable {k B A} [Algebra k A] [IsScalarTower k B A]

/-- `L⁺_∇(Y)` at `x_I`, `Y = Spec A` an affine D-scheme (`DA`): the `X_dR`-maps `D̂_{x,∇} → Y∇`,
i.e. the `B`-algebra maps `A → O(D_x)` horizontal for `DA` and the connection of `O(D_x)` along `X`,
which treats the functions on the test scheme `Spec R` as constants.
See more: glc-ii-kac-moody-fle, §B.4.2.
Catalogue: rt-def-arc-space-2. -/
abbrev HorizontalArcPoints (DA : Algebra.DAlgebra k B A) (x : I → B →ₐ[k] R) :=
  {f : A →ₐ[B] MeromorphicJets.MultiFormalDisc x //
    ∀ ξ a, f (DA.conn ξ a) = (MeromorphicJets.discConnection x).conn ξ (f a)}

/-- `L_∇(Y)` at `x_I`, `Y = Spec A` an affine D-scheme (`DA`): the `X_dR`-maps `D^×_{x,∇} → Y∇`,
i.e. the `B`-algebra maps `A → O(D_x^×)` horizontal for `DA` and the connection of `O(D_x^×)` along
`X`, which treats the functions on the test scheme `Spec R` as constants.
See more: glc-ii-kac-moody-fle, §B.4.6.
Catalogue: rt-def-loop-space-3. -/
abbrev HorizontalLoopPoints (DA : Algebra.DAlgebra k B A) (x : I → B →ₐ[k] R) :=
  {f : A →ₐ[B] MeromorphicJets.MultiPuncturedDisc x //
    ∀ ξ a, f (DA.conn ξ a) = (MeromorphicJets.puncturedDiscConnection x).conn ξ (f a)}

variable (k B) (𝒢 : Type u) [CommRing 𝒢] [HopfAlgebra B 𝒢]

/-- The jets `J(𝒢)` of a group scheme `𝒢` over `X ⊇ Spec B` at `x : Spec R → X`: the group
`𝒢(D_x)`; for `G` constant, `𝒢 = B ⊗ H`, with fibre `G(O_x)` at a point `x`.
See more: beilinson-drinfeld-hitchin, §2.8.1, unnumbered.
Catalogue: rt-con-jet-scheme-arc-space-algebraic-group. -/
abbrev CurveJetGroup (x : B →ₐ[k] R) := Points B 𝒢 (MeromorphicJets.FormalDisc x)

/-- Heinloth's `L⁺𝒢(T) = 𝒢((C × T)^∧_{s × T})` at `T = Spec R'` over `S = Spec k`, for a section
`s : B → k` of the chart: `J(𝒢)` at `s_T`. `L𝒢(T)` is `MeromorphicJetGroup k B 𝒢 s_T` only
Zariski locally on `T` (see upstream `poleSubmonoid`).
See more: heinloth-uniformization-g-bundles, §2, unnumbered, functor (1), p. 6.
Catalogue: rt-def-positive-loop-group. -/
abbrev PositiveLoopGroup (s : B →ₐ[k] k) (R' : Type u) [CommRing R'] [Algebra k R'] :=
  CurveJetGroup k B 𝒢 ((Algebra.ofId k R').comp s)

/-- `L⁺𝒢 ⊆ L𝒢`, i.e. `J(𝒢) → J^mer(𝒢)` at `x`, induced by `O(D_x) → K_x`.
See more: heinloth-uniformization-g-bundles, §2, unnumbered, functor (1), p. 6.
Catalogue: rt-def-positive-loop-group. -/
def CurveJetGroup.toMeromorphicJetGroup (x : B →ₐ[k] R) :
    CurveJetGroup k B 𝒢 x →* MeromorphicJetGroup k B 𝒢 x :=
  pointsMap B 𝒢 (IsScalarTower.toAlgHom B _ _)

end Curve

section Formal

variable {k : Type u} [CommRing k] (L : CommAlgCat.{u} k ⥤ GrpCat.{u})

/-- `a ∈ L(R)` is infinitesimally close to `1`: `a ↦ 1` in `L(R/J)` for a nilpotent ideal `J`, i.e.
`a` is an `R`-point of the formal neighbourhood of the unit of `L`.
See more: beilinson-drinfeld-hitchin, section 2.6.4, Remark.
Catalogue: rt-con-formal-neighbourhood-identification-alpha-x-wedge. -/
def IsNearOne (R : CommAlgCat.{u} k) (a : L.obj R) : Prop :=
  ∃ J : Ideal R, IsNilpotent J ∧ (L.map (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k J))).hom a = 1

variable (P : ∀ R, Subgroup (L.obj R))
  (hP : ∀ {R S : CommAlgCat.{u} k} (φ : R ⟶ S), ∀ p ∈ P R, (L.map φ).hom p ∈ P S)

/-- `Spf O_(L,P)` on points: the formal neighbourhood of the base point `P·1` of `P\L`, the points
of `L` infinitesimally close to `1` modulo `P` (on the naive quotient; for `L → P\L` formally smooth
these are the points of the formal completion of the fpqc quotient at `P·1`).
See more: beilinson-drinfeld-hitchin, section 2.6.4, Remark.
Catalogue: rt-con-formal-neighbourhood-identification-alpha-x-wedge. -/
def formalCosetNeighborhood : CommAlgCat.{u} k ⥤ Type u where
  obj R := Quotient ((QuotientGroup.rightRel (P R)).comap
    (Subtype.val : {a : L.obj R // IsNearOne L R a} → L.obj R))
  map {R S} φ := TypeCat.ofHom (Quotient.map
    (fun a => ⟨(L.map φ).hom a.1, by
      obtain ⟨J, hJ, ha⟩ := a.2
      obtain ⟨n, hn⟩ := hJ
      refine ⟨J.map φ.hom, ⟨n, by
        rw [← Ideal.map_pow, hn, Ideal.zero_eq_bot, Ideal.map_bot]
        exact Ideal.zero_eq_bot.symm⟩, ?_⟩
      have hq : φ ≫ CommAlgCat.ofHom (Ideal.Quotient.mkₐ k (J.map φ.hom)) =
          CommAlgCat.ofHom (Ideal.Quotient.mkₐ k J) ≫
            CommAlgCat.ofHom (Ideal.quotientMapₐ (J.map φ.hom) φ.hom Ideal.le_comap_map) :=
        CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)
      rw [← GrpCat.comp_apply, ← L.map_comp, hq, L.map_comp, GrpCat.comp_apply, ha,
        map_one]⟩)
    fun a b h => by
      change QuotientGroup.rightRel (P R) a.1 b.1 at h
      change QuotientGroup.rightRel (P S) ((L.map φ).hom a.1) ((L.map φ).hom b.1)
      rw [QuotientGroup.rightRel_apply] at h ⊢
      rw [← map_inv, ← map_mul]
      exact hP φ _ h)
  map_id R := by
    ext z
    induction z using Quotient.inductionOn
    exact congrArg _ (Subtype.ext (by change (L.map (𝟙 R)).hom _ = _; rw [L.map_id]; rfl))
  map_comp {R S T} φ ψ := by
    ext z
    induction z using Quotient.inductionOn
    exact congrArg _ (Subtype.ext (by
      change (L.map (φ ≫ ψ)).hom _ = (L.map ψ).hom ((L.map φ).hom _)
      rw [L.map_comp]; rfl))

variable (Xh X : CommAlgCat.{u} k ⥤ Type u) [∀ R, MulAction (L.obj R) (Xh.obj R)]
  (hact : ∀ {R S : CommAlgCat.{u} k} (φ : R ⟶ S) (a : L.obj R) (y : Xh.obj R),
    Xh.map φ (a • y) = (L.map φ).hom a • Xh.map φ y)
  (π : Xh ⟶ X) (hπ : ∀ R, ∀ p ∈ P R, ∀ y, π.app R (p • y) = π.app R y)

/-- BD's `α_{x̂} : Spf O → X` on functors of points: for a group prestack `L` acting on `X̂`, a
`P`-invariant `π : X̂ → X` (`P ≤ L`) and a point `x̂ ∈ X̂(k)`, `P·a ↦ π(a·x̂)` on the points `a`
of `L` infinitesimally close to `1`; it lands in the formal neighbourhood of `x = π(x̂)`.
See more: beilinson-drinfeld-hitchin, section 2.6.4, Remark.
Catalogue: rt-con-formal-neighbourhood-identification-alpha-x-wedge. -/
def lpCoordinateMap (xh : Xh.obj (CommAlgCat.of k k)) : formalCosetNeighborhood L P hP ⟶ X where
  app R := TypeCat.ofHom (Quotient.lift
    (fun a : {a : L.obj R // IsNearOne L R a} =>
      π.app R (a.1 • Xh.map (CommAlgCat.ofHom (Algebra.ofId k R)) xh))
    fun a b h => by
      change QuotientGroup.rightRel (P R) a.1 b.1 at h
      rw [QuotientGroup.rightRel_apply] at h
      change π.app R (a.1 • _) = π.app R (b.1 • _)
      rw [← hπ R _ h (a.1 • Xh.map (CommAlgCat.ofHom (Algebra.ofId k R)) xh), smul_smul,
        inv_mul_cancel_right])
  naturality R S φ := by
    ext z
    induction z using Quotient.inductionOn with
    | h a =>
      change π.app S ((L.map φ).hom a.1 • Xh.map (CommAlgCat.ofHom (Algebra.ofId k S)) xh) =
        X.map φ (π.app R (a.1 • Xh.map (CommAlgCat.ofHom (Algebra.ofId k R)) xh))
      have hu : CommAlgCat.ofHom (Algebra.ofId k R) ≫ φ = CommAlgCat.ofHom (Algebra.ofId k S) :=
        CommAlgCat.hom_ext (Subsingleton.elim _ _)
      rw [← NatTrans.naturality_apply, hact, ← Functor.map_comp_apply, hu]

end Formal

end AlgebraicGeometry

namespace PowerSeries

variable (R : Type*) [CommRing R]

/-- `End₀ O(R)`: the `R`-algebra endomorphisms `f` of `R⟦t⟧` with `f(t) ∈ tR⟦t⟧`, a monoid under
composition; the `R`-points of the affine semigroup scheme `End₀ O`.
See more: beilinson-drinfeld-hitchin, §9.1.4.
Catalogue: rt-def-affine-semigroup-scheme-end0-o-endomorphism-0-end0-o. -/
def endZero : Submonoid (R⟦X⟧ →ₐ[R] R⟦X⟧) where
  carrier := {f | f X ∈ Ideal.span {X}}
  one_mem' := Ideal.mem_span_singleton_self X
  mul_mem' {f g} hf hg := by
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hg
    show f (g X) ∈ Ideal.span {X}
    rw [← ha, map_mul]
    exact Ideal.mul_mem_left _ _ hf

/-- The element `0 ∈ End₀ O(R)`, the endomorphism `t ↦ 0`, i.e. `f ↦ f(0)`.
See more: beilinson-drinfeld-hitchin, §9.1.4.
Catalogue: rt-def-affine-semigroup-scheme-end0-o-endomorphism-0-end0-o. -/
def endZeroZero : endZero R :=
  ⟨{ (C (R := R)).comp (constantCoeff (R := R)) with
      commutes' := fun r => by
        change C (constantCoeff (algebraMap R R⟦X⟧ r)) = algebraMap R R⟦X⟧ r
        rw [algebraMap_apply, constantCoeff_C] }, by
    change C (constantCoeff (X : R⟦X⟧)) ∈ Ideal.span {X}
    rw [constantCoeff_X, map_zero]
    exact Ideal.zero_mem _⟩

end PowerSeries

namespace HopfAlgebra

section Lie

attribute [local instance 100] LieRing.ofAssociativeRing

variable (B 𝒢 : Type*) [CommRing B] [CommRing 𝒢] [HopfAlgebra B 𝒢]

/-- The point-derivations `X : 𝒢 → B` at the unit `ε` of `G = Spec 𝒢` over `Spec B`,
`X(ab) = ε(a)X(b) + ε(b)X(a)`: a Lie subalgebra of the convolution algebra of `B`-linear maps
`𝒢 → B` under the commutator `[X, Y] = (X ⊗ Y) ∘ Δ - (Y ⊗ X) ∘ Δ`.
See more: heinloth-uniformization-g-bundles, §Notations, unnumbered.
Catalogue: rt-not-lie-algebra-group-scheme. -/
def pointDerivations : LieSubalgebra B (WithConv (𝒢 →ₗ[B] B)) where
  carrier := {X | ∀ a b, X.ofConv (a * b) = counit a * X.ofConv b + counit b * X.ofConv a}
  add_mem' {X Y} hX hY a b := by
    change X.ofConv (a * b) + Y.ofConv (a * b) = _
    rw [hX, hY]
    change _ = counit a * (X.ofConv b + Y.ofConv b) + counit b * (X.ofConv a + Y.ofConv a)
    ring
  zero_mem' a b := by
    change (0 : B) = counit a * 0 + counit b * 0
    ring
  smul_mem' c X hX a b := by
    change c • X.ofConv (a * b) = counit a * (c • X.ofConv b) + counit b * (c • X.ofConv a)
    rw [hX, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  lie_mem' {X Y} hX hY a b := by
    have key : ∀ {X Y : WithConv (𝒢 →ₗ[B] B)},
        (∀ a b, X.ofConv (a * b) = counit a * X.ofConv b + counit b * X.ofConv a) →
        (∀ a b, Y.ofConv (a * b) = counit a * Y.ofConv b + counit b * Y.ofConv a) →
        ∀ a b, (X * Y).ofConv (a * b) = counit a * (X * Y).ofConv b +
          counit b * (X * Y).ofConv a + X.ofConv a * Y.ofConv b + X.ofConv b * Y.ofConv a := by
      intro X Y hX hY a b
      let F : WithConv (𝒢 →ₗ[B] B) → WithConv (𝒢 →ₗ[B] B) → 𝒢 ⊗[B] 𝒢 →ₗ[B] B :=
        fun f g => LinearMap.mul' B B ∘ₗ TensorProduct.map f.ofConv g.ofConv
      have hF : ∀ f g c, (f * g).ofConv c = F f g (comul c) := fun _ _ _ => rfl
      have hgen : ∀ u v : 𝒢 ⊗[B] 𝒢, F X Y (u * v) =
          F 1 1 u * F X Y v + F 1 Y u * F X 1 v + F X 1 u * F 1 Y v + F X Y u * F 1 1 v := by
        intro u v
        induction u using TensorProduct.induction_on with
        | zero => simp only [zero_mul, map_zero, add_zero]
        | add u u' hu hu' => simp only [add_mul, map_add, hu, hu']; ring
        | tmul a₁ a₂ =>
          induction v using TensorProduct.induction_on with
          | zero => simp only [mul_zero, map_zero, add_zero]
          | add v v' hv hv' => simp only [mul_add, map_add, hv, hv']; ring
          | tmul b₁ b₂ =>
            simp only [F, Algebra.TensorProduct.tmul_mul_tmul, LinearMap.coe_comp,
              Function.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply, hX, hY,
              LinearMap.convOne_apply, Algebra.algebraMap_self, RingHom.id_apply]
            ring
      rw [hF, Bialgebra.comul_mul, hgen]
      simp only [← hF, one_mul, mul_one, LinearMap.convOne_apply, Algebra.algebraMap_self,
        RingHom.id_apply]
      ring
    change (X * Y).ofConv (a * b) - (Y * X).ofConv (a * b) =
      counit a * ((X * Y).ofConv b - (Y * X).ofConv b) +
        counit b * ((X * Y).ofConv a - (Y * X).ofConv a)
    rw [key hX hY, key hY hX]
    ring

/-- `Lie(G)` of the affine group scheme `G = Spec 𝒢` over `Spec B` (a chart of the curve): the
point-derivations `𝒢 → B` at the unit section (the tangent space `(I/I²)^∨`, `I = ker ε`), with
the Lie bracket the commutator of convolution; a vector bundle when `G` is smooth.
See more: heinloth-uniformization-g-bundles, §Notations, unnumbered.
Catalogue: rt-not-lie-algebra-group-scheme. -/
def Lie : Type _ := pointDerivations B 𝒢

/-- The Lie ring `Lie(G)`: the commutator of convolution.
See more: heinloth-uniformization-g-bundles, §Notations, unnumbered.
Catalogue: rt-not-lie-algebra-group-scheme. -/
instance : LieRing (Lie B 𝒢) := inferInstanceAs (LieRing (pointDerivations B 𝒢))

/-- The Lie algebra `Lie(G)` over `B`.
See more: heinloth-uniformization-g-bundles, §Notations, unnumbered.
Catalogue: rt-not-lie-algebra-group-scheme. -/
instance : LieAlgebra B (Lie B 𝒢) := inferInstanceAs (LieAlgebra B (pointDerivations B 𝒢))

end Lie

end HopfAlgebra
