import Canon.AlgebraicGeometry.Perfectoid.SpaceOverFq
import Canon.AlgebraicGeometry.Adic.AdicSpace.Affinoid.Sanity
import Canon.AlgebraicGeometry.Adic.StructurePresheaf.Sanity
import Canon.AlgebraicGeometry.Perfectoid.Space.Sanity
import Canon.Topology.Algebra.HuberRing.PowerBoundedSubring.Sanity
import Canon.Lemmas.AdicSpace.DiscreteField
import Canon.Lemmas.AdicSpace.SpaNonarchimedeanField
import Canon.Lemmas.HuberRing.BanachAlgebra
import Canon.Lemmas.HuberRing.LaurentSeriesField
import Canon.Lemmas.HuberRing.PerfectoidFieldFp

/-!
# Tests for perfectoid spaces over a finite field

* Perfectoid Tate algebras over a finite field `F` of characteristic `p`: every Banach algebra
  over a nonarchimedean field that is an `F`-algebra with bijective Frobenius is one, so every
  complete nonarchimedean field over `F` with bijective Frobenius is one, for instance every
  algebraically closed one and the completion `C` of an algebraic closure of `𝔽_p((X))`, and so
  is the zero ring. Such an algebra has characteristic `p` and unique `p`-th roots, is reduced
  and Hausdorff, and is the ring of global sections of its adic spectra. Discrete fields and
  discretely valued fields such as `𝔽_p((X))` are not perfectoid Tate algebras.
  On complete nonarchimedean fields the notion agrees with the perfectoid Tate rings of
  `IsPerfectoidTateRing`.
* Perfectoid spaces over `F`: the affinoid ones `Spa(R, R⁺)`, whose global sections form a
  perfect ring, the one-point space `Spa(C, 𝒪_C)` with the norm as its valuation, and the empty
  space. A perfectoid space over `F` is an adic space, `p = 0` in its ring of global sections,
  and every point has a neighbourhood with a topologically nilpotent unit. The adic spaces
  `Spa(ℚ₂, ℤ₂)`, `Spa(K, K)` for a discrete field `K`, and `Spa(𝔽_p((X)), 𝔽_p[[X]])` are not
  perfectoid spaces over a finite field.
-/

section SpaceOverFq

open CategoryTheory Opposite TopologicalSpace Topology AlgebraicGeometry Filter

open scoped PowerSeries LaurentSeries

universe u

/-! ### Perfectoid Tate algebras over a finite field -/

section Algebra

variable (F : Type*) [Field F] [Finite F]

/-- The source's form gives the notion: a Banach algebra `R` over a nonarchimedean field `K`
(a complete commutative normed `K`-algebra whose norm is ultrametric, with `‖1‖ = 1`) that is an
`F`-algebra with bijective Frobenius is a perfectoid Tate `F`-algebra. Every nonzero `ϖ ∈ K` with
`‖ϖ‖ < 1` gives a topologically nilpotent unit of `R`; for `K = F((ϖ))` with its `ϖ`-adic norm
this is the definition as printed. -/
theorem IsPerfectoidTateAlgebra.of_normedAlgebra (K : Type*) [NontriviallyNormedField K]
    (R : Type*) [NormedCommRing R] [IsUltrametricDist R] [NormOneClass R] [NormedAlgebra K R]
    [CompleteSpace R] [Algebra F R] (h : Function.Bijective fun x : R => x ^ ringChar F) :
    IsPerfectoidTateAlgebra F R :=
  ⟨BanachAlgebra.isTateRing K R, inferInstance,
    fun G hG hC => BanachAlgebra.exists_le_nhds_of_cauchy G hG hC, h⟩

/-- Example (perfectoid fields): a complete nonarchimedean field `K` over `F` on which the
Frobenius `x ↦ x ^ p` is bijective is a perfectoid Tate `F`-algebra. Every nonzero `ϖ` with
`‖ϖ‖ < 1` is a topologically nilpotent unit, and the norm of `K` makes it a Banach algebra over
`F((ϖ))`. -/
theorem IsPerfectoidTateAlgebra.of_nonarchimedeanField (K : Type*) [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [Algebra F K]
    (h : Function.Bijective fun x : K => x ^ ringChar F) : IsPerfectoidTateAlgebra F K :=
  ⟨NonarchimedeanField.isTateRing, inferInstance,
    fun G hG hC => NonarchimedeanField.exists_le_nhds_of_cauchy G hG hC, h⟩

/-- Link with perfectoid Tate rings: a complete nonarchimedean field `K` over `F` is a perfectoid
Tate `F`-algebra exactly when it is a perfectoid Tate ring for the characteristic `p` of `F`. -/
theorem isPerfectoidTateAlgebra_iff_isPerfectoidTateRing (K : Type*) [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [Algebra F K] :
    IsPerfectoidTateAlgebra F K ↔ IsPerfectoidTateRing K (ringChar F) := by
  have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  have : CharP K (ringChar F) :=
    charP_of_injective_algebraMap (algebraMap F K).injective (ringChar F)
  rw [PerfectoidSpaceSanity.isPerfectoidTateRing_iff_perfectRing]
  refine ⟨fun h => PerfectRing.ofSurjective K (ringChar F) h.bijective_frobenius.2, fun h => ?_⟩
  exact IsPerfectoidTateAlgebra.of_nonarchimedeanField F K (bijective_frobenius K (ringChar F))

/-- Example (algebraically closed fields): a complete algebraically closed nonarchimedean field
`C` over `F` is a perfectoid Tate `F`-algebra. -/
theorem IsPerfectoidTateAlgebra.of_isAlgClosed (C : Type*) [NontriviallyNormedField C]
    [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [Algebra F C] :
    IsPerfectoidTateAlgebra F C := by
  have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  have : Fact (ringChar F).Prime := ⟨hp⟩
  have : CharP C (ringChar F) :=
    charP_of_injective_algebraMap (algebraMap F C).injective (ringChar F)
  exact IsPerfectoidTateAlgebra.of_nonarchimedeanField F C
    ⟨frobenius_inj C (ringChar F), fun x => IsAlgClosed.exists_pow_nat_eq x hp.pos⟩

/-- Characterisation: a perfectoid Tate `F`-algebra has characteristic `p`, and each of its
elements has exactly one `p`-th root. -/
theorem IsPerfectoidTateAlgebra.existsUnique_pow_eq {R : Type*} [CommRing R]
    [TopologicalSpace R] [Algebra F R] (h : IsPerfectoidTateAlgebra F R) (x : R) :
    ((ringChar F : ℕ) : R) = 0 ∧ ∃! y : R, y ^ ringChar F = x := by
  refine ⟨?_, h.bijective_frobenius.existsUnique x⟩
  rw [← map_natCast (algebraMap F R), CharP.cast_eq_zero, map_zero]

/-- Characterisation: a perfectoid Tate `F`-algebra is Hausdorff: if `1` is topologically
nilpotent in it, it is the zero ring. -/
theorem IsPerfectoidTateAlgebra.subsingleton_of_isTopologicallyNilpotent_one {R : Type*}
    [CommRing R] [TopologicalSpace R] [Algebra F R] (h : IsPerfectoidTateAlgebra F R)
    (h1 : IsTopologicallyNilpotent (1 : R)) : Subsingleton R := by
  have := h.t2Space
  have h2 : Tendsto (fun _ : ℕ => (1 : R)) atTop (𝓝 0) := by
    unfold IsTopologicallyNilpotent at h1
    simpa only [one_pow] using h1
  exact subsingleton_of_zero_eq_one (tendsto_nhds_unique h2 tendsto_const_nhds)

/-- Characterisation: a perfectoid Tate `F`-algebra is reduced, since its Frobenius is
injective. -/
theorem IsPerfectoidTateAlgebra.isReduced {R : Type*} [CommRing R] [TopologicalSpace R]
    [Algebra F R] (h : IsPerfectoidTateAlgebra F R) : IsReduced R := by
  have hp : 2 ≤ ringChar F := (CharP.char_is_prime F (ringChar F)).two_le
  have hinj : ∀ k : ℕ, ∀ x : R, x ^ ringChar F ^ k = 0 → x = 0 := fun k => by
    induction k with
    | zero => exact fun x hx => by rwa [pow_zero, pow_one] at hx
    | succ k ih =>
      intro x hx
      rw [pow_succ, pow_mul] at hx
      exact ih x (h.bijective_frobenius.1 (hx.trans (zero_pow (by omega)).symm))
  refine ⟨fun x ⟨n, hn⟩ => hinj n x ?_⟩
  exact pow_eq_zero_of_le (Nat.lt_pow_self hp).le hn

/-- Degenerate case: the zero ring is a perfectoid Tate `F`-algebra; its element `0 = 1` is a
topologically nilpotent unit. -/
theorem isPerfectoidTateAlgebra_of_subsingleton (R : Type*) [CommRing R] [TopologicalSpace R]
    [Subsingleton R] [Algebra F R] : IsPerfectoidTateAlgebra F R := by
  refine ⟨{ toIsHuberRing := (HuberPair.ofDiscrete R).isHuberRing
            exists_isPseudoUniformizer := ⟨0, isUnit_of_subsingleton 0,
              tendsto_const_nhds.congr fun _ => Subsingleton.elim _ _⟩ },
    inferInstance, fun _ _ _ => ⟨0, fun s hs => ?_⟩,
    ⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨0, Subsingleton.elim _ _⟩⟩⟩
  have h : s = Set.univ := Set.eq_univ_of_forall fun x => by
    rw [Subsingleton.elim x (0 : R)]
    exact mem_of_mem_nhds hs
  rw [h]
  exact univ_mem

/-- Characterisation: for a perfectoid Tate `F`-algebra `R` and `X = Spa(R, R⁺)`, the ring of
global sections of `𝒪_X` is `R`: every global section is defined by exactly one element of `R`,
since `R` is complete and Hausdorff. -/
theorem IsPerfectoidTateAlgebra.toStructureSections_bijective {R : Type u} [CommRing R]
    [TopologicalSpace R] [Algebra F R] (hR : IsPerfectoidTateAlgebra F R) (P : HuberPair R) :
    Function.Bijective (Spa.toStructureSections P Set.univ) := by
  have := hR.t2Space
  have := hR.isTateRing
  let _ : UniformSpace R := IsTopologicalAddGroup.rightUniformSpace R
  have : IsUniformAddGroup R := isUniformAddGroup_of_addCommGroup
  have : NonarchimedeanRing R := PowerBoundedSubringSanity.nonarchimedeanRing_of_isHuberRing
  have : CompleteSpace R := ⟨fun {f} hf => hR.exists_le_nhds_of_cauchy f hf.1 fun V hV => by
    have h1 : {q : R × R | q.2 - q.1 ∈ V} ∈ f ×ˢ f := hf.2 (by
      rw [uniformity_eq_comap_nhds_zero' R]
      exact Filter.mem_comap.2 ⟨V, hV, fun q hq => by
        show q.2 - q.1 ∈ V
        rw [sub_eq_add_neg]
        exact hq⟩)
    obtain ⟨S₁, hS₁, S₂, hS₂, hS⟩ := Filter.mem_prod_iff.1 h1
    exact ⟨S₁ ∩ S₂, inter_mem hS₁ hS₂, fun x hx y hy =>
      hS (Set.mk_mem_prod hy.1 hx.2)⟩⟩
  exact Spa.structureSections_const_univ_bijective R P

/-- Non-example: a field with the discrete topology is not a perfectoid Tate `F`-algebra,
perfect or not: it has no topologically nilpotent unit. -/
theorem not_isPerfectoidTateAlgebra_of_discreteTopology (K : Type*) [Field K]
    [TopologicalSpace K] [DiscreteTopology K] [Algebra F K] : ¬ IsPerfectoidTateAlgebra F K := by
  intro h
  obtain ⟨ϖ, hu, hnil⟩ := h.isTateRing.exists_isPseudoUniformizer
  obtain ⟨n, hn⟩ := (hnil.eventually ((isOpen_discrete ({0} : Set K)).mem_nhds rfl)).exists
  exact (hu.pow n).ne_zero hn

/-- Non-example (discretely valued fields): a nonarchimedean field `K` over `F` whose norm has
a largest value `‖π‖` below `1`, as the norm of a discretely valued field has at a uniformiser
`π`, is not a perfectoid Tate `F`-algebra: `π` has no `p`-th root. -/
theorem not_isPerfectoidTateAlgebra_of_forall_norm_le (K : Type*) [NontriviallyNormedField K]
    [Algebra F K] {π : K} (hπ0 : π ≠ 0) (hπ1 : ‖π‖ < 1) (hπ : ∀ x : K, ‖x‖ < 1 → ‖x‖ ≤ ‖π‖) :
    ¬ IsPerfectoidTateAlgebra F K := fun h => by
  have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  obtain ⟨y, hy⟩ := h.bijective_frobenius.2 π
  have hy' : ‖y‖ ^ ringChar F = ‖π‖ := by
    rw [← norm_pow]
    exact congrArg norm hy
  have hy0 : 0 < ‖y‖ := norm_pos_iff.2 fun h0 => hπ0 (by
    rw [← show y ^ ringChar F = π from hy, h0]
    exact zero_pow hp.ne_zero)
  have hy1 : ‖y‖ < 1 := by
    by_contra hge
    exact absurd (hy' ▸ one_le_pow₀ (not_lt.1 hge)) (not_le.2 hπ1)
  have h2 := hπ y hy1
  rw [← hy'] at h2
  exact absurd h2 (not_le.2 (pow_lt_self_of_lt_one₀ hy0 hy1 hp.one_lt))

/-- Non-example: the field `𝔽_p((X))` of Laurent series is a complete Hausdorff Tate ring over
`𝔽_p`, with topologically nilpotent unit `X`, and is not a perfectoid Tate `𝔽_p`-algebra: `X` has
no `p`-th root. -/
theorem not_isPerfectoidTateAlgebra_laurentSeries (p : ℕ) [Fact p.Prime] :
    ¬ IsPerfectoidTateAlgebra (ZMod p) (ZMod p)⸨X⸩ := by
  intro h
  obtain ⟨y, hy⟩ := h.bijective_frobenius.2 ((PowerSeries.X : (ZMod p)⟦X⟧) : (ZMod p)⸨X⸩)
  have hy' : y ^ p = ((PowerSeries.X : (ZMod p)⟦X⟧) : (ZMod p)⸨X⸩) :=
    (congrArg (fun n => y ^ n) (ZMod.ringChar_zmod_n p)).symm.trans hy
  have h1 := LaurentSeriesField.le_valuation_X_sub_pow (K := ZMod p)
    (Fact.out : p.Prime).two_le y
  rw [hy', sub_self, map_zero] at h1
  exact WithZero.exp_ne_zero (le_antisymm h1 zero_le)

end Algebra

/-! ### Perfectoid spaces over a finite field -/

section Space

variable (F : Type*) [Field F] [Finite F]

/-- The affinoid perfectoid space `Spa(R, R⁺)` over `F`, for a sheafy Huber pair `(R, R⁺)` with
`R` a perfectoid Tate `F`-algebra: the affinoid adic space `Spa(R, R⁺)` with the map
`F → R → 𝒪(Spa(R, R⁺))`; the whole space is a chart. -/
noncomputable def Spa.perfectoidSpaceOver {R : Type u} [CommRing R] [TopologicalSpace R]
    [Algebra F R] (P : HuberPair R) (hP : P.IsSheafy) (hR : IsPerfectoidTateAlgebra F R) :
    PerfectoidSpaceOver.{u} F where
  toValuedRingedSpace := Spa.valuedSpace P hP
  structureMap := (Spa.toStructureSections P _).comp (algebraMap F R)
  exists_chart _ := ⟨⊤, trivial, R, _, _, _, P, hP, (Spa.valuedSpace P hP).restrictTopIso, hR,
    fun _ => rfl⟩

/-- Value: the underlying adic space of the affinoid perfectoid space `Spa(R, R⁺)` over `F` is
the affinoid adic space `Spa(R, R⁺)`, and its structure map sends `a ∈ F` to the global section
defined by the image of `a` in `R`. -/
theorem Spa.perfectoidSpaceOver_eq {R : Type u} [CommRing R] [TopologicalSpace R] [Algebra F R]
    (P : HuberPair R) (hP : P.IsSheafy) (hR : IsPerfectoidTateAlgebra F R) :
    (Spa.perfectoidSpaceOver F P hP hR).toValuedRingedSpace = Spa.valuedSpace P hP ∧
      ∀ a : F, (Spa.perfectoidSpaceOver F P hP hR).structureMap a =
        Spa.toStructureSections P _ (algebraMap F R a) :=
  ⟨rfl, fun _ => rfl⟩

/-- Value: the ring of global sections of the affinoid perfectoid space `Spa(R, R⁺)` over `F`
is perfect, as `R` is: its Frobenius `f ↦ f ^ p` is bijective. -/
theorem Spa.perfectoidSpaceOver_bijective_frobenius {R : Type u} [CommRing R]
    [TopologicalSpace R] [Algebra F R] (P : HuberPair R) (hP : P.IsSheafy)
    (hR : IsPerfectoidTateAlgebra F R) :
    Function.Bijective fun f :
      (Spa.perfectoidSpaceOver F P hP hR).toValuedRingedSpace.presheaf.obj (op ⊤) =>
        f ^ ringChar F := by
  let e : R ≃+* Spa.structureSections P Set.univ :=
    RingEquiv.ofBijective _ (hR.toStructureSections_bijective F P)
  have key : Function.Bijective fun f : Spa.structureSections P Set.univ => f ^ ringChar F := by
    refine ⟨fun f g hfg => ?_, fun g => ?_⟩
    · have h : e.symm f ^ ringChar F = e.symm g ^ ringChar F := by
        rw [← map_pow, ← map_pow]
        exact congrArg e.symm hfg
      exact e.symm.injective (hR.bijective_frobenius.1 h)
    · obtain ⟨r, hr⟩ := hR.bijective_frobenius.2 (e.symm g)
      refine ⟨e r, ?_⟩
      have h : e r ^ ringChar F = e (e.symm g) := by
        rw [← map_pow]
        exact congrArg e hr
      exact h.trans (e.apply_symm_apply g)
  exact key

/-- Degenerate case: the empty space is a perfectoid space over `F`, the affinoid perfectoid
space of the zero ring. -/
theorem isEmpty_perfectoidSpaceOver_punit :
    IsEmpty (Spa.perfectoidSpaceOver F (HuberPair.ofDiscrete PUnit.{u + 1})
      (Spa.isSheafy_of_subsingleton _)
      (isPerfectoidTateAlgebra_of_subsingleton F PUnit)).toValuedRingedSpace.carrier :=
  Spa.isEmpty_of_subsingleton _

variable {F}

/-- Characterisation: a perfectoid space over `F` is an adic space. -/
theorem AlgebraicGeometry.PerfectoidSpaceOver.isAdicSpace (S : PerfectoidSpaceOver.{u} F) :
    S.toValuedRingedSpace.IsAdicSpace := fun x => by
  obtain ⟨U, hx, R, _, _, _, P, hP, e, -, -⟩ := S.exists_chart x
  exact ⟨U, hx, R, _, _, P, hP, ⟨e⟩⟩

/-- Characterisation: the ring `𝒪_S(S)` of a perfectoid space `S` over `F` has characteristic
`p`. -/
theorem AlgebraicGeometry.PerfectoidSpaceOver.natCast_ringChar (S : PerfectoidSpaceOver.{u} F) :
    ((ringChar F : ℕ) : S.toValuedRingedSpace.presheaf.obj (op ⊤)) = 0 := by
  rw [← map_natCast S.structureMap, CharP.cast_eq_zero, map_zero]

/-- Characterisation (perfectoid spaces are analytic): every point of a perfectoid space over
`F` has an open neighbourhood `W` with a section `ϖ ∈ 𝒪_S(W)` that is a topologically nilpotent
unit. -/
theorem AlgebraicGeometry.PerfectoidSpaceOver.exists_isUnit_isTopologicallyNilpotent
    (S : PerfectoidSpaceOver.{u} F) (x : S.toValuedRingedSpace.carrier) :
    ∃ W : Opens S.toValuedRingedSpace.carrier, x ∈ W ∧
      ∃ ϖ : S.toValuedRingedSpace.presheaf.obj (op W),
        IsUnit ϖ ∧ IsTopologicallyNilpotent ϖ := by
  obtain ⟨U, hx, R, _, _, _, P, hP, e, hR, -⟩ := S.exists_chart x
  obtain ⟨ϖ, hu, hnil⟩ := hR.isTateRing.exists_isPseudoUniformizer
  let W : Opens S.toValuedRingedSpace.carrier :=
    U.isOpenEmbedding.functor.obj ((Opens.map e.hom.hom.base).obj ⊤)
  let ψ : R →+* S.toValuedRingedSpace.presheaf.obj (op W) :=
    (e.hom.hom.c.app (op ⊤)).1.comp (Spa.toStructureSections P _)
  have hψ : Continuous ψ :=
    (e.hom.hom.c.app (op ⊤)).2.comp (Spa.continuous_toStructureSections P _)
  refine ⟨W, ⟨⟨x, hx⟩, trivial, rfl⟩, ψ ϖ, hu.map ψ, ?_⟩
  have h := (hψ.tendsto 0).comp hnil
  rw [map_zero] at h
  refine h.congr fun n => ?_
  exact map_pow ψ ϖ n

end Space

/-! ### The perfectoid space of a perfectoid field -/

section Examples

open PerfectoidFieldFp

variable (p : ℕ) [Fact p.Prime]

/-- Example: the completion `C` of an algebraic closure of `𝔽_p((X))` is a perfectoid Tate
`𝔽_p`-algebra. -/
theorem isPerfectoidTateAlgebra_perfectoidFp :
    IsPerfectoidTateAlgebra (ZMod p) (PerfectoidFp p) :=
  IsPerfectoidTateAlgebra.of_nonarchimedeanField (ZMod p) (PerfectoidFp p) (by
    rw [ZMod.ringChar_zmod_n]
    exact bijective_frobenius (PerfectoidFp p) p)

/-- Example: the perfectoid space `Spa(C, 𝒪_C)` over `𝔽_p`, for `C` the completion of an
algebraic closure of `𝔽_p((X))` and `𝒪_C` its closed unit ball. -/
noncomputable def perfectoidPoint : PerfectoidSpaceOver.{0} (ZMod p) :=
  Spa.perfectoidSpaceOver (ZMod p) (NonarchimedeanField.huberPair (PerfectoidFp p))
    (Spa.NonarchimedeanField.isSheafy (PerfectoidFp p))
    (isPerfectoidTateAlgebra_perfectoidFp p)

/-- Value: the perfectoid space `Spa(C, 𝒪_C)` has exactly one point. -/
theorem perfectoidPoint_carrier :
    Nonempty (perfectoidPoint p).toValuedRingedSpace.carrier ∧
      Subsingleton (perfectoidPoint p).toValuedRingedSpace.carrier :=
  ⟨Spa.NonarchimedeanField.nonempty_spa, Spa.NonarchimedeanField.subsingleton_spa⟩

/-- Value: at the point of `Spa(C, 𝒪_C)` the valuation of the stalk compares the germs of two
elements of `C` by their norms. -/
theorem perfectoidPoint_vle_germ_iff (x : (perfectoidPoint p).toValuedRingedSpace.carrier)
    (a b : PerfectoidFp p) :
    ((perfectoidPoint p).toValuedRingedSpace.valuation x).vle
        (TopCat.Presheaf.germ ((perfectoidPoint p).toValuedRingedSpace.presheaf ⋙
          forget₂ TopCommRingCat CommRingCat) ⊤ x trivial
          (Spa.toStructureSections (NonarchimedeanField.huberPair (PerfectoidFp p)) _ a))
        (TopCat.Presheaf.germ ((perfectoidPoint p).toValuedRingedSpace.presheaf ⋙
          forget₂ TopCommRingCat CommRingCat) ⊤ x trivial
          (Spa.toStructureSections (NonarchimedeanField.huberPair (PerfectoidFp p)) _ b)) ↔
      ‖a‖ ≤ ‖b‖ :=
  (Spa.valuedSpace_vle_germ_iff _ _ x a b).trans (Spa.NonarchimedeanField.vle_iff x a b)

/-- Value: the structure map of `Spa(C, 𝒪_C)` sends `a ∈ 𝔽_p` to the section defined by the
image of `a` in `C`. -/
theorem perfectoidPoint_structureMap (a : ZMod p) :
    (perfectoidPoint p).structureMap a =
      Spa.toStructureSections (NonarchimedeanField.huberPair (PerfectoidFp p)) _
        (algebraMap (ZMod p) (PerfectoidFp p) a) :=
  rfl

end Examples

/-! ### Adic spaces that are not perfectoid spaces over a finite field -/

section NonExamples

variable {F : Type*} [Field F] [Finite F]

/-- Non-example: the affinoid adic space `Spa(ℚ₂, ℤ₂)` is not a perfectoid space over a finite
field, with any structure map: its ring of global sections `ℚ₂` has characteristic `0`. -/
theorem AlgebraicGeometry.PerfectoidSpaceOver.toValuedRingedSpace_ne_Q2
    (S : PerfectoidSpaceOver.{0} F) :
    S.toValuedRingedSpace ≠
      Spa.valuedSpace SheafyHuberPairs.huberPair₂ SheafyHuberPairs.isSheaf₂ := by
  obtain ⟨X, s, -⟩ := S
  rintro rfl
  have : NonarchimedeanRing ℚ_[2] :=
    { is_nonarchimedean := NonarchimedeanAddGroup.is_nonarchimedean }
  have h0 : ((ringChar F : ℕ) : Spa.structureSections SheafyHuberPairs.huberPair₂ Set.univ) =
      0 := by
    have h1 := map_natCast s (ringChar F)
    rw [CharP.cast_eq_zero, map_zero] at h1
    exact h1.symm
  have h2 := (Spa.structureSections_const_univ_bijective ℚ_[2] SheafyHuberPairs.huberPair₂).1
    (((map_natCast (Spa.structureSections.const SheafyHuberPairs.huberPair₂ Set.univ)
      (ringChar F)).trans h0).trans (map_zero _).symm)
  exact CharP.ringChar_ne_zero_of_finite F (Nat.cast_eq_zero.1 h2)

/-- Non-example: for a field `K` with the discrete topology, of any characteristic and perfect or
not, the affinoid adic space `Spa(K, K)` is not a perfectoid space over a finite field: its rings
of sections have no topologically nilpotent unit. -/
theorem AlgebraicGeometry.PerfectoidSpaceOver.toValuedRingedSpace_ne_discreteField
    (K : Type u) [Field K] [TopologicalSpace K] [DiscreteTopology K]
    (S : PerfectoidSpaceOver.{u} F) :
    S.toValuedRingedSpace ≠
      Spa.valuedSpace (HuberPair.ofDiscrete K) (Spa.DiscreteField.isSheafy K) := by
  obtain ⟨X, s, hc⟩ := S
  rintro rfl
  obtain ⟨W, hW, ϖ, hu, hnil⟩ :=
    PerfectoidSpaceOver.exists_isUnit_isTopologicallyNilpotent ⟨_, s, hc⟩
      (Spa.DiscreteField.point K)
  have hW' : Spa.DiscreteField.point K ∈ (W.1 : Set (Spa (HuberPair.ofDiscrete K))) := hW
  have hsub := Spa.DiscreteField.subset_of_mem K hW'
  have h1 := ((Spa.DiscreteField.continuous_ev K _ hsub).tendsto 0).comp hnil
  rw [map_zero] at h1
  obtain ⟨n, hn⟩ := (h1.eventually ((isOpen_discrete ({0} : Set K)).mem_nhds rfl)).exists
  have h2 : Spa.DiscreteField.ev K _ hsub (ϖ ^ n) = 0 := hn
  exact ((hu.pow n).map (Spa.DiscreteField.ev K _ hsub)).ne_zero h2

/-- Non-example: for a complete nonarchimedean field `K` on which `x ↦ x ^ p` is not surjective,
the affinoid adic space `Spa(K, K°)` is not a perfectoid space over `F`, with any structure map,
although `K` has topologically nilpotent units: the ring of sections over a chart around the
point would be perfect, and it maps onto `K`. -/
theorem AlgebraicGeometry.PerfectoidSpaceOver.toValuedRingedSpace_ne_of_not_surjective
    (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (hK : ¬ Function.Surjective fun x : K => x ^ ringChar F) (S : PerfectoidSpaceOver.{u} F) :
    S.toValuedRingedSpace ≠ Spa.valuedSpace (NonarchimedeanField.huberPair K)
      (Spa.NonarchimedeanField.isSheafy K) := by
  obtain ⟨X, s, hc⟩ := S
  rintro rfl
  refine hK fun a => ?_
  obtain ⟨U, hx, R, _, _, _, P, hP, e, hR, -⟩ :=
    hc (Spa.normPoint (NonarchimedeanField.huberPair K))
  let W : Opens (Spa (NonarchimedeanField.huberPair K)) :=
    U.isOpenEmbedding.functor.obj ((Opens.map e.hom.hom.base).obj ⊤)
  have hxW : Spa.normPoint (NonarchimedeanField.huberPair K) ∈ W := ⟨⟨_, hx⟩, trivial, rfl⟩
  let ψ : Spa.structureSections P Set.univ →+*
      Spa.structureSections (NonarchimedeanField.huberPair K) (W : Set _) :=
    (e.hom.hom.c.app (op ⊤)).1
  have hψ : Function.Surjective ψ := by
    have h1 : IsIso e.hom.hom := (ValuedRingedSpace.isoHom e).isIso_hom
    have h2 : IsIso e.hom.hom.c := PresheafedSpace.c_isIso_of_iso _
    have h3 : IsIso (e.hom.hom.c.app (op ⊤)) := inferInstance
    exact fun y => ⟨(inv (e.hom.hom.c.app (op ⊤))).1 y,
      congrArg (fun f => f.1 y) (IsIso.inv_hom_id (e.hom.hom.c.app (op ⊤)))⟩
  have hnonarch : NonarchimedeanRing K :=
    { is_nonarchimedean := NonarchimedeanAddGroup.is_nonarchimedean }
  obtain ⟨e₁, -, -, he₁⟩ := Spa.RationalPresentation.exists_ringEquiv_completedRing_one K
  have hsub : Spa.rationalOpen (NonarchimedeanField.huberPair K)
      (Spa.RationalPresentation.one K).T (Spa.RationalPresentation.one K).s ⊆ (W : Set _) :=
    fun y _ => Subsingleton.elim (Spa.normPoint _) y ▸ hxW
  let ev : Spa.structureSections (NonarchimedeanField.huberPair K) (W : Set _) →+* K :=
    e₁.toRingHom.comp ((Pi.evalRingHom
      (fun p : {p : Spa.RationalPresentation K //
        Spa.rationalOpen (NonarchimedeanField.huberPair K) p.T p.s ⊆ (W : Set _)} =>
          p.1.CompletedRing) ⟨Spa.RationalPresentation.one K, hsub⟩).comp
      (Spa.structureSections (NonarchimedeanField.huberPair K) (W : Set _)).subtype)
  have hev : ∀ b : K, ev (Spa.toStructureSections _ _ b) = b := fun b => he₁ b
  obtain ⟨g, hg⟩ := hψ (Spa.toStructureSections _ _ a)
  obtain ⟨r, rfl⟩ := (hR.toStructureSections_bijective F P).2 g
  obtain ⟨r', rfl⟩ := hR.bijective_frobenius.2 r
  refine ⟨ev (ψ (Spa.toStructureSections P Set.univ r')), ?_⟩
  show ev (ψ (Spa.toStructureSections P Set.univ r')) ^ ringChar F = a
  rw [← map_pow, ← map_pow, ← map_pow]
  exact (congrArg ev hg).trans (hev a)

/-- Non-example: the affinoid adic space `Spa(𝔽_p((X)), 𝔽_p[[X]])` is an adic space over `𝔽_p`
with a topologically nilpotent unit `X`, and is not a perfectoid space over `𝔽_p`: `X` has no
`p`-th root. -/
theorem AlgebraicGeometry.PerfectoidSpaceOver.toValuedRingedSpace_ne_laurentFp (p : ℕ)
    [Fact p.Prime] (S : PerfectoidSpaceOver.{0} (ZMod p)) :
    S.toValuedRingedSpace ≠
      Spa.valuedSpace (NonarchimedeanField.huberPair (PerfectoidFieldFp.LaurentFp p))
        (Spa.NonarchimedeanField.isSheafy (PerfectoidFieldFp.LaurentFp p)) := by
  refine S.toValuedRingedSpace_ne_of_not_surjective _ ?_
  rw [ZMod.ringChar_zmod_n]
  exact PerfectoidFieldFp.LaurentFp.not_surjective_pow p

end NonExamples

end SpaceOverFq
