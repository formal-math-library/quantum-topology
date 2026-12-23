import Canon.AlgebraicTopology.HQFT.Cohomological.Sanity
import Canon.AlgebraicTopology.HQFT.Cohomological.Semi
import Canon.Lemmas.ComplementaryLemmas.HQFT.CoverCohomological
import Canon.Lemmas.ComplementaryLemmas.HQFT.DoubleCover
import Canon.Lemmas.ComplementaryLemmas.HQFT.FundamentalClasses
import Canon.Lemmas.ComplementaryLemmas.HQFT.Pants
import Canon.Lemmas.ComplementaryLemmas.HQFT.TwistProduct

noncomputable section

open CategoryTheory TopCat HQFT HQFT.Model ComplementaryLemmas Canon.Models.Annulus
open scoped DirectSum TensorProduct

universe u

namespace SemiCohomologicalSanity

variable {n : ℕ} {X : Type u} [TopologicalSpace X] {x : X} {K : Type u} [CommRing K]
  {π : Type*} [Group π] {G : Subgroup π} {E : Type u} [TopologicalSpace E]

/-- The module `A^θ_M` is spanned by any one of its generators `⟨a⟩`. -/
theorem exists_smul_primitiveGen {Φ : FundamentalClasses.{u} n}
    {θ : (TopCat.of X).singularCocycles (Additive Kˣ) (n + 1)} {M : XManifold.{u} X x n}
    (a : Φ.cycles M.toPointedClosedManifold) (v : primitiveSpace K Φ θ M) :
    ∃ r : K, v = r • primitiveGen K Φ θ a := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  induction v using Finsupp.induction_linear with
  | zero => exact ⟨0, (Submodule.Quotient.mk_zero _).trans (zero_smul K _).symm⟩
  | add v w hv hw =>
    obtain ⟨r, hr⟩ := hv
    obtain ⟨s, hs⟩ := hw
    exact ⟨r + s, (Submodule.Quotient.mk_add _).trans
      ((congrArg₂ (· + ·) hr hs).trans (add_smul r s _).symm)⟩
  | single b r =>
    obtain ⟨c, hc⟩ := (Φ.mem_cycles_iff _ b.1 b.2 a.1).mp a.2
    have hb := HQFT.primitiveGen_eq_smul K Φ θ b a c hc
    exact ⟨r * _, ((congrArg _ (Finsupp.smul_single_one b r).symm).trans
      (Submodule.Quotient.mk_smul _ r _)).trans ((congrArg (r • ·) hb).trans
        (mul_smul r _ _).symm)⟩

section Identification

variable {Φ : FundamentalClasses.{u} n} {T : SubgroupCovering X x π G E}
  {θ : (TopCat.of E).singularCocycles (Additive Kˣ) (n + 1)}

/-- Linear maps on the module of a cohomological HQFT agree if they agree on one generator of each
summand: the generators `⟨a⟩` of a summand are multiples of each other. -/
theorem cohomological_hom_ext {M : XManifold.{u} X x n} {V : Type*} [AddCommGroup V] [Module K V]
    {f f' : (cohomological K Φ T θ).space M →ₗ[K] V} (a : Φ.cycles M.toPointedClosedManifold)
    (h : ∀ g, f (cohomologicalGen Φ T θ g a) = f' (cohomologicalGen Φ T θ g a)) : f = f' := by
  classical
  refine DirectSum.linearMap_ext K fun g => LinearMap.ext fun v => ?_
  obtain ⟨r, hr⟩ := exists_smul_primitiveGen (M := T.liftManifold M g) a v
  have hv : DirectSum.lof K _ (fun g => primitiveSpace K Φ θ (T.liftManifold M g)) g v =
      r • cohomologicalGen Φ T θ g a := (congrArg _ hr).trans (map_smul _ r _)
  exact (congrArg f hv).trans ((map_smul f r _).trans ((congrArg (r • ·) (h g)).trans
    ((map_smul f' r _).symm.trans (congrArg f' hv).symm)))

variable {k : Kˣ} {ρ : XCobordism.{u} X x n → ℤ}

/-- The comparison of two HQFTs that are isomorphic to the same rescaled cohomological HQFT. -/
def comparison {H H' : HQFT.{u} X x n K} (I : RescaledCohomologicalIso H Φ T θ k ρ)
    (I' : RescaledCohomologicalIso H' Φ T θ k ρ) : H ⟶ H' where
  app M := ((I.iso M).trans (I'.iso M).symm).toLinearMap
  app_act {M N} f := LinearMap.ext fun v => (I'.iso N).injective <| by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply, I.iso_act, I'.iso_act]
  app_tensor {M N L} D := by
    obtain ⟨a, ha⟩ := Φ.nonempty M.toPointedClosedManifold
    obtain ⟨b, hb⟩ := Φ.nonempty N.toPointedClosedManifold
    have hc := Φ.cycles_disjointUnion _ _ L.toPointedClosedManifold
      ⟨D.i, D.isLocalDiffeomorph_i.contMDiff.continuous⟩
      ⟨D.j, D.isLocalDiffeomorph_j.contMDiff.continuous⟩
      ⟨.of_continuous_injective_isOpenMap D.isLocalDiffeomorph_i.contMDiff.continuous
          D.injective_i D.isLocalDiffeomorph_i.isLocalHomeomorph.isOpenMap,
        .of_continuous_injective_isOpenMap D.isLocalDiffeomorph_j.contMDiff.continuous
          D.injective_j D.isLocalDiffeomorph_j.isLocalHomeomorph.isOpenMap,
        D.isPreserving_i, D.isPreserving_j, D.isCompl_range⟩ a ha b hb
    have h := cohomological_hom_ext (K := K) (T := T) (θ := θ) (M := L)
      (f := (H'.tensorIso D).toLinearMap ∘ₗ (I'.iso L).symm.toLinearMap)
      (f' := TensorProduct.map ((I.iso M).trans (I'.iso M).symm).toLinearMap
          ((I.iso N).trans (I'.iso N).symm).toLinearMap ∘ₗ
        (H.tensorIso D).toLinearMap ∘ₗ (I.iso L).symm.toLinearMap) ⟨_, hc⟩ fun g => by
        let gM : T.Lifts M.charMap :=
          ⟨g.1.comp ⟨D.i, D.isLocalDiffeomorph_i.contMDiff.continuous⟩, ContinuousMap.ext fun m =>
            (DFunLike.congr_fun g.2 (D.i m)).trans (D.charMap_i m)⟩
        let gN : T.Lifts N.charMap :=
          ⟨g.1.comp ⟨D.j, D.isLocalDiffeomorph_j.contMDiff.continuous⟩, ContinuousMap.ext fun m =>
            (DFunLike.congr_fun g.2 (D.j m)).trans (D.charMap_j m)⟩
        have h := I.iso_tensor D gM gN g (fun _ => rfl) (fun _ => rfl) ⟨a, ha⟩ ⟨b, hb⟩ ⟨_, hc⟩ rfl
        have h' := I'.iso_tensor D gM gN g (fun _ => rfl) (fun _ => rfl) ⟨a, ha⟩ ⟨b, hb⟩ ⟨_, hc⟩ rfl
        refine h'.trans (Eq.symm ((congrArg _ h).trans ?_))
        refine (TensorProduct.map_tmul _ _ _ _).trans ?_
        exact congrArg₂ _ (congrArg (I'.iso M).symm (LinearEquiv.apply_symm_apply _ _))
          (congrArg (I'.iso N).symm (LinearEquiv.apply_symm_apply _ _))
    refine LinearMap.ext fun v => ?_
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      LinearEquiv.trans_apply] using LinearMap.congr_fun h (I.iso L v)
  app_unit M hM := by
    obtain ⟨a, ha⟩ := Φ.nonempty M.toPointedClosedManifold
    have h := cohomological_hom_ext (K := K) (T := T) (θ := θ) (M := M)
      (f := (H'.unitIso M hM).toLinearMap ∘ₗ (I'.iso M).symm.toLinearMap)
      (f' := (H.unitIso M hM).toLinearMap ∘ₗ (I.iso M).symm.toLinearMap) ⟨a, ha⟩ fun g =>
        (I'.iso_unit M hM g ⟨a, ha⟩).trans (I.iso_unit M hM g ⟨a, ha⟩).symm
    refine LinearMap.ext fun v => ?_
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      LinearEquiv.trans_apply] using LinearMap.congr_fun h (I.iso M v)
  app_τ W := LinearMap.ext fun v => (I'.iso W.xBase₁).injective <|
    ((I'.iso W.xBase₁).apply_symm_apply _).trans ((I.iso_τ W v).trans (Eq.symm
      ((I'.iso_τ W _).trans (congrArg _ ((I'.iso W.xBase₀).apply_symm_apply _)))))

/-- The splitting law determines the theory: two HQFTs isomorphic to the same rescaled cohomological
HQFT are isomorphic. -/
theorem nonempty_iso {H H' : HQFT.{u} X x n K} (I : RescaledCohomologicalIso H Φ T θ k ρ)
    (I' : RescaledCohomologicalIso H' Φ T θ k ρ) : Nonempty (H ≅ H') :=
  ⟨{ hom := comparison I I'
     inv := comparison I' I
     hom_inv_id := HQFT.Hom.ext (funext fun M => LinearMap.ext fun v => by
       show (I.iso M).symm (I'.iso M ((I'.iso M).symm (I.iso M v))) = v
       rw [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply])
     inv_hom_id := HQFT.Hom.ext (funext fun M => LinearMap.ext fun v => by
       show (I'.iso M).symm (I.iso M ((I.iso M).symm (I'.iso M v))) = v
       rw [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]) }⟩

end Identification

variable {Φ : FundamentalClasses.{u} 1}

/-- A semi-cohomological HQFT that is not zero on a connected X-manifold has a summand. -/
theorem exists_pos {H : HQFT.{u} X x 1 K} (h : IsSemiCohomological K π Φ H)
    (M : XManifold.{u} X x 1) (hM : ConnectedSpace M.M) [Nontrivial (H.space M)] :
    ∃ (m : ℕ) (Hs : Fin m → HQFT.{u} X x 1 K), 0 < m ∧ Nonempty (DirectSumSplitting H Hs) := by
  obtain ⟨-, m, Hs, ⟨S⟩, -⟩ := h
  refine ⟨m, Hs, Nat.pos_of_ne_zero fun hm => ?_, ⟨S⟩⟩
  subst hm
  have := S.subsingleton_of_isEmpty M hM
  exact false_of_nontrivial_of_subsingleton (H.space M)

/-- Rescaling changes only `τ`: the summands of a semi-cohomological HQFT have the modules of
cohomological HQFTs, up to isomorphism. -/
theorem exists_space_equiv {H : HQFT.{u} X x 1 K} (h : IsSemiCohomological K π Φ H) :
    ∃ (m : ℕ) (Hs : Fin m → HQFT.{u} X x 1 K), Nonempty (DirectSumSplitting H Hs) ∧
      ∀ i, ∃ (G : Subgroup π) (E : Type u) (_ : TopologicalSpace E)
        (T : SubgroupCovering X x π G E) (θ : (TopCat.of E).singularCocycles (Additive Kˣ) (1 + 1)),
        ∀ M, Nonempty ((Hs i).space M ≃ₗ[K] (cohomological K Φ T θ).space M) := by
  obtain ⟨-, m, Hs, S, h⟩ := h
  exact ⟨m, Hs, S, fun i => by
    obtain ⟨k, G, E, t, T, θ, ⟨I⟩⟩ := h i
    exact ⟨G, E, t, T, θ, fun M => ⟨I.iso M⟩⟩⟩

/-- An HQFT isomorphic to the `k^{ρ₀}`-rescaling of a cohomological HQFT is semi-cohomological, with
one summand. -/
theorem isSemiCohomological_of_iso {H : HQFT.{u} X x 1 K} {k : Kˣ} {T : SubgroupCovering X x π G E}
    {θ : (TopCat.of E).singularCocycles (Additive Kˣ) (1 + 1)}
    (I : RescaledCohomologicalIso H Φ T θ k fun W => W.semiCharacteristic) :
    IsSemiCohomological K π Φ H :=
  ⟨T.isEilenbergMacLaneOne, 1, fun _ => H, directSumSplitting_self K H,
    fun _ => ⟨k, G, E, inferInstance, T, θ, ⟨I⟩⟩⟩

section Example

variable {n : ℕ} {X : Type} [TopologicalSpace X] {x : X} {K : Type} [CommRing K]
  {π : Type*} [Group π] {G : Subgroup π} {E : Type} [TopologicalSpace E]

/-- The theory of lifts through a finite covering is the cohomological theory of the covering and
the zero cocycle, for every rescaling by `1`. -/
def coverRescaledIso (Φ : FundamentalClasses.{0} n) (T : SubgroupCovering X x π G E)
    (ρ : XCobordism.{0} X x n → ℤ) :
    RescaledCohomologicalIso (coverHQFT T.p T.isCoveringMap
      (fun y => (T.finite_fiber y).to_subtype) K) Φ T 0 1 ρ where
  iso M := coverIso K Φ T.toFiniteCovering M
  iso_act f v := coverIso_act f v
  iso_τ W v := coverIso_rescale_τ ρ W v
  iso_tensor D gM gN gL hM hN a b c _ := by
    refine (congrArg _ (coverIso_symm_lof gL c)).trans ((coverTensorIso_single D _ 1).trans ?_)
    refine congrArg₂ _ ?_ ?_
    · exact (congrArg (Finsupp.single · 1) (Lifts.ext hM)).trans (coverIso_symm_lof gM a).symm
    · exact (congrArg (Finsupp.single · 1) (Lifts.ext hN)).trans (coverIso_symm_lof gN b).symm
  iso_unit M hM g a :=
    (congrArg _ (coverIso_symm_lof g a)).trans (coverUnitIso_single M hM _ 1)

/-- **A semi-cohomological HQFT**: the theory over the circle that counts the lifts through the
double cover. Its module is of rank two for a circle that is wound an even number of times around
the target, and zero for an odd number. -/
theorem isSemiCohomological_dblHQFT :
    IsSemiCohomological K (Multiplicative ℤ) (fundamentalClasses 0) (dblHQFT K) :=
  isSemiCohomological_of_iso (coverRescaledIso _ DoubleCover.covering _)

section Product

variable {Φ : FundamentalClasses.{0} n} {T : SubgroupCovering X x π G E}
  {θ : (TopCat.of E).singularCocycles (Additive Kˣ) (n + 1)}

/-- The map of a cobordism vanishes on the summand of a lift that does not extend. -/
theorem cohomological_τ_eq_zero {W : XCobordism.{0} X x n} (g : T.Lifts W.xBase₀.charMap)
    (h : ∀ G, T.restrict₀ G ≠ g) (a : Φ.cycles W.xBase₀.toPointedClosedManifold) :
    (cohomological K Φ T θ).τ W (cohomologicalGen Φ T θ g a) = 0 := by
  classical
  refine finsum_induction (fun f : (cohomological K Φ T θ).space W.xBase₀ →ₗ[K]
    (cohomological K Φ T θ).space W.xBase₁ => f (cohomologicalGen Φ T θ g a) = 0) rfl
      (fun f f' hf hf' => ?_) fun G => ?_
  · rw [LinearMap.add_apply, hf, hf', add_zero]
  · have hc : DirectSum.component K _ (fun g => primitiveSpace K Φ θ (T.liftManifold W.xBase₀ g))
        (T.restrict₀ G) (cohomologicalGen Φ T θ g a) = 0 :=
      (DirectSum.component.of K _ _ _).trans (dif_neg (h G).symm)
    exact (congrArg (fun w => DirectSum.lof K _ (fun g => primitiveSpace K Φ θ
      (T.liftManifold W.xBase₁ g)) (T.restrict₁ G) ((primitiveCohomological K Φ θ).τ
        (T.liftCobordism W G) w)) hc).trans ((congrArg _ (map_zero _)).trans (map_zero _))

variable {k : Kˣ} {ρ : XCobordism.{0} X x n → ℤ}

/-- The map of a cobordism `W` with two incoming pieces vanishes on the product of the summands of
two lifts that no lift on `W` extends. -/
theorem τ_tmul_eq_zero {H : HQFT.{0} X x n K} (I : RescaledCohomologicalIso H Φ T θ k ρ)
    {M N : XManifold.{0} X x n} {W : XCobordism.{0} X x n} (D : M.DisjointUnion N W.xBase₀)
    (gM : T.Lifts M.charMap) (gN : T.Lifts N.charMap)
    (h : ∀ G : T.Lifts W.charMap, (∀ m, G.1 (W.incl₀ (D.i m)) = gM.1 m) →
      ¬ ∀ m, G.1 (W.incl₀ (D.j m)) = gN.1 m)
    (a : Φ.cycles M.toPointedClosedManifold) (b : Φ.cycles N.toPointedClosedManifold) :
    H.τ W ((H.tensorIso D).symm ((I.iso M).symm (cohomologicalGen Φ T θ gM a) ⊗ₜ
      (I.iso N).symm (cohomologicalGen Φ T θ gN b))) = 0 := by
  let G₀ := (liftsProdEquiv T.p D).symm ((liftsEquiv _ _).symm gM, (liftsEquiv _ _).symm gN)
  have h0 : liftsProdMap D G₀ = ((liftsEquiv _ _).symm gM, (liftsEquiv _ _).symm gN) :=
    (liftsProdEquiv T.p D).apply_symm_apply _
  let gL : T.Lifts W.xBase₀.charMap := liftsEquiv T.toFiniteCovering _ G₀
  have hM : ∀ m, gL.1 (D.i m) = gM.1 m := fun m => congrArg (fun c => c.1.1 m) h0
  have hN : ∀ m, gL.1 (D.j m) = gN.1 m := fun m => congrArg (fun c => c.2.1 m) h0
  have hc := Φ.cycles_disjointUnion _ _ W.xBase₀.toPointedClosedManifold
    ⟨D.i, D.isLocalDiffeomorph_i.contMDiff.continuous⟩
    ⟨D.j, D.isLocalDiffeomorph_j.contMDiff.continuous⟩
    ⟨.of_continuous_injective_isOpenMap D.isLocalDiffeomorph_i.contMDiff.continuous
        D.injective_i D.isLocalDiffeomorph_i.isLocalHomeomorph.isOpenMap,
      .of_continuous_injective_isOpenMap D.isLocalDiffeomorph_j.contMDiff.continuous
        D.injective_j D.isLocalDiffeomorph_j.isLocalHomeomorph.isOpenMap,
      D.isPreserving_i, D.isPreserving_j, D.isCompl_range⟩ a.1 a.2 b.1 b.2
  have h1 := I.iso_tensor D gM gN gL hM hN a b ⟨_, hc⟩ rfl
  refine (congrArg (H.τ W) ((LinearEquiv.symm_apply_eq _).2 h1.symm)).trans
    ((I.iso W.xBase₁).injective ?_)
  refine (I.iso_τ W _).trans (Eq.trans ?_ (map_zero _).symm)
  refine (congrArg (((k ^ ρ W : Kˣ) : K) • ·) ((congrArg ((cohomological K Φ T θ).τ W)
    ((I.iso W.xBase₀).apply_symm_apply _)).trans (cohomological_τ_eq_zero gL (fun G hG => ?_)
      ⟨_, hc⟩))).trans (smul_zero _)
  exact h G (fun m => (congrArg (fun g => g.1 (D.i m)) hG).trans (hM m))
    fun m => (congrArg (fun g => g.1 (D.j m)) hG).trans (hN m)

/-- **The multiplication of a semi-cohomological theory splits.** Over a connected surface with a
constant map and two equal incoming curves, the module of the curve is spanned by vectors with
vanishing products. -/
theorem exists_span_eq_top {Φ : FundamentalClasses.{0} 1} {H : HQFT.{0} X x 1 K}
    (h : IsSemiCohomological K π Φ H) {M : XManifold.{0} X x 1} (hM : ConnectedSpace M.M)
    {W : XCobordism.{0} X x 1} (hW : ConnectedSpace W.W) (hc : ∀ w, W.charMap w = x)
    (h₁ : ConnectedSpace W.xBase₁.M) (D : M.DisjointUnion M W.xBase₀) :
    ∃ (ι : Type) (e : ι → H.space M), Submodule.span K (Set.range e) = ⊤ ∧
      ∀ i j, i ≠ j → H.τ W ((H.tensorIso D).symm (e i ⊗ₜ e j)) = 0 := by
  classical
  obtain ⟨-, m, Hs, ⟨S⟩, hs⟩ := h
  choose k G E t T θ hI using hs
  let I i := (hI i).some
  obtain ⟨a, ha⟩ := Φ.nonempty M.toPointedClosedManifold
  let u i (g : (T i).Lifts M.charMap) : (Hs i).space M :=
    ((I i).iso M).symm (cohomologicalGen Φ (T i) (θ i) g ⟨a, ha⟩)
  let e (p : Σ i, (T i).Lifts M.charMap) : H.space M :=
    (S.iso M hM).symm (DirectSum.lof K _ (fun i => (Hs i).space M) p.1 (u p.1 p.2))
  refine ⟨_, e, ?_, ?_⟩
  · let N := Submodule.span K (Set.range e)
    have h0 : N.mkQ ∘ₗ (S.iso M hM).symm.toLinearMap = 0 := by
      refine DirectSum.linearMap_ext K fun i => ?_
      have h2 : (N.mkQ ∘ₗ (S.iso M hM).symm.toLinearMap ∘ₗ
          DirectSum.lof K _ (fun i => (Hs i).space M) i) ∘ₗ ((I i).iso M).symm.toLinearMap = 0 :=
        cohomological_hom_ext ⟨a, ha⟩ fun g =>
          (Submodule.Quotient.mk_eq_zero N).2 (Submodule.subset_span ⟨⟨i, g⟩, rfl⟩)
      refine LinearMap.ext fun y => ?_
      refine Eq.trans ?_ (LinearMap.congr_fun h2 ((I i).iso M y))
      exact congrArg (fun y => N.mkQ ((S.iso M hM).symm (DirectSum.lof K _
        (fun i => (Hs i).space M) i y))) (((I i).iso M).symm_apply_apply y).symm
    refine (Submodule.eq_top_iff').2 fun v => (Submodule.Quotient.mk_eq_zero N).1 ?_
    exact (congrArg N.mkQ ((S.iso M hM).symm_apply_apply v).symm).trans (LinearMap.congr_fun h0 _)
  · rintro ⟨i, g⟩ ⟨j, g'⟩ hne
    by_cases hij : i = j
    · subst hij
      refine (S.iso W.xBase₁ h₁).injective ((S.τ_pants_eq W hW D hM hM h₁ i _ _).trans ?_)
      rw [map_zero]
      refine (congrArg _ (τ_tmul_eq_zero (I i) D g g' (fun G hG hG' => hne ?_) _ _)).trans
        (map_zero _)
      have hG0 := Lifts.apply_eq_of_const (T i).isCoveringMap hc
        ((liftsEquiv (T i).toFiniteCovering W.charMap).symm G)
      exact congrArg _ (Subtype.ext (ContinuousMap.ext fun m =>
        (hG m).symm.trans ((hG0 _ _).trans (hG' m))))
    · exact S.τ_pants_ne W hW D hM hM i j hij _ _

/-- A space spanned by vectors of which at most one is not zero is a line. -/
theorem exists_smul_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {ι : Type*} {e : ι → V}
    (he : Submodule.span K (Set.range e) = ⊤) (h : ∀ i j, i ≠ j → e i = 0 ∨ e j = 0) :
    ∃ u : V, ∀ v, ∃ c : K, c • u = v := by
  have key (u : V) (hu : ∀ i, e i ∈ Submodule.span K {u}) : ∀ v, ∃ c : K, c • u = v := fun v =>
    Submodule.mem_span_singleton.1 (Submodule.span_le.2 (Set.range_subset_iff.2 hu)
      (he.symm ▸ Submodule.mem_top : v ∈ Submodule.span K (Set.range e)))
  by_cases h0 : ∀ i, e i = 0
  · exact ⟨0, key 0 fun i => (h0 i).symm ▸ Submodule.zero_mem _⟩
  · push Not at h0
    obtain ⟨i, hi⟩ := h0
    refine ⟨e i, key _ fun j => ?_⟩
    by_cases hij : i = j
    · exact hij ▸ Submodule.mem_span_singleton_self _
    · exact ((h i j hij).resolve_left hi).symm ▸ Submodule.zero_mem _

/-- **A theory that is not semi-cohomological**: the twist of the theory of the double cover by the
exchange of the two sheets. Its multiplication on the circle with the constant map, given by a pair
of pants, is that of the complex numbers, and a semi-cohomological theory has real numbers only. -/
theorem not_isSemiCohomological_signTwist {Φ : FundamentalClasses.{0} 1} :
    ¬ IsSemiCohomological ℝ π Φ (signTwist (dblHQFT ℝ) (dblDeckHom ℝ) dblDeckHom_app_app) := by
  intro h
  have hC : ConnectedSpace (constCircle (0 : Circ)).M := inferInstanceAs (ConnectedSpace Circ)
  have h₁ : ConnectedSpace (pantsX (0 : Circ)).xBase₁.M :=
    (pantsOut (0 : Circ)).toDiffeomorph.surjective.connectedSpace
      (pantsOut (0 : Circ)).toDiffeomorph.continuous
  obtain ⟨ι, e, he, h0⟩ := exists_span_eq_top h hC inferInstance (fun _ => rfl) h₁ (pantsIn 0)
  have h2 i j (hij : i ≠ j) : e i = 0 ∨ e j = 0 :=
    eq_zero_or_eq_zero_of_signTwist (fun _ => rfl) h₁.toNonempty.some (pantsIn 0) (h0 i j hij)
  obtain ⟨u, hu⟩ := exists_smul_eq he h2
  change CoverSpace (windCirc 2) ℝ (constCircle (0 : Circ)) at u
  have hu (v : CoverSpace (windCirc 2) ℝ (constCircle (0 : Circ))) :
    ∃ c : ℝ, c • u = v := hu v
  let A : Lifts (windCirc 2) (constCircle (0 : Circ)).charMap :=
    constLift (fun _ => rfl) 0 (smul_zero _)
  let B := A.deck halfShift windCirc_two_halfShift
  have hAB : B ≠ A := fun h => half_ne_zero ((zero_add _).symm.trans
    (congrArg (fun G => G.1 (0 : Circ)) h))
  obtain ⟨a, ha⟩ := hu (Finsupp.single A (1 : ℝ))
  obtain ⟨b, hb⟩ := hu (Finsupp.single B (1 : ℝ))
  have hA : a * u A = 1 := (DFunLike.congr_fun ha A).trans Finsupp.single_eq_same
  have hA' : a * u B = 0 := (DFunLike.congr_fun ha B).trans (Finsupp.single_eq_of_ne hAB)
  have hB : b * u B = 1 := (DFunLike.congr_fun hb B).trans Finsupp.single_eq_same
  rcases mul_eq_zero.1 hA' with h | h
  · exact zero_ne_one (((congrArg (· * u A) h).trans (zero_mul _)).symm.trans hA)
  · exact zero_ne_one (((congrArg (b * ·) h).trans (mul_zero _)).symm.trans hB)

end Product

end Example

end SemiCohomologicalSanity

end
