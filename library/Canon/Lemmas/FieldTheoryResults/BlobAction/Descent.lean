/-
The inclusion into the translation model is a deformation retraction.
-/
import Canon.Lemmas.FieldTheoryResults.BlobAction.Contraction
import Canon.Lemmas.FieldTheoryResults.BlobAction.NormalChains

/-!
# Descent along the translation model

If elements joined to `1` act as the identity on the homology of `B` and the chains of normal
simplices are acyclic, then `B` is a deformation retract of its translation model, as soon as
its modules are projective.

## Main results

* `FieldTheoryResults.BlobAction.Translation.exists_retraction`.
-/

open CategoryTheory DirectSum Simplicial

universe u

noncomputable section

namespace FieldTheoryResults.BlobAction.Translation

open ChainFactorization

variable {R : Type u} [CommRing R] {G : Type u} [TopologicalSpace G] [Group G] [ContinuousMul G]
  (B : ChainComplex (ModuleCat.{u} R) ℕ)

section Coefficients

variable {q : ℕ}

/-- An integral combination of normal simplices with one coefficient. -/
def spread {j : ℕ} : (Normal G j →₀ ℤ) →ₗ[ℤ] B.X q →ₗ[R] Normal G j →₀ B.X q :=
  Finsupp.linearCombination ℤ fun s => Finsupp.lsingle s

omit [ContinuousMul G] in
/-- One simplex with one coefficient. -/
theorem spread_single {j : ℕ} (s : Normal G j) (m : ℤ) (b : B.X q) :
    spread B (Finsupp.single s m) b = m • Finsupp.single s b := by
  rw [spread, Finsupp.linearCombination_single, LinearMap.smul_apply, Finsupp.lsingle_apply]

/-- A linear map of integral combinations, with coefficients. -/
def extend {j k : ℕ} (f : (Normal G j →₀ ℤ) →ₗ[ℤ] (Normal G k →₀ ℤ)) :
    (Normal G j →₀ B.X q) →ₗ[R] (Normal G k →₀ B.X q) :=
  Finsupp.lsum R fun s => spread B (f (Finsupp.single s 1))

omit [ContinuousMul G] in
/-- The extension on one simplex with a coefficient. -/
theorem extend_single {j k : ℕ} (f : (Normal G j →₀ ℤ) →ₗ[ℤ] (Normal G k →₀ ℤ)) (s : Normal G j)
    (b : B.X q) : extend B f (Finsupp.single s b) = spread B (f (Finsupp.single s 1)) b := by
  rw [extend, Finsupp.lsum_single]

omit [ContinuousMul G] in
/-- The extension on one combination with a coefficient. -/
theorem extend_spread {j k : ℕ} (f : (Normal G j →₀ ℤ) →ₗ[ℤ] (Normal G k →₀ ℤ))
    (v : Normal G j →₀ ℤ) (b : B.X q) : extend B f (spread B v b) = spread B (f v) b := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp only [map_add, LinearMap.add_apply, hv, hw]
  | single s m =>
    rw [spread_single, map_zsmul, extend_single,
      show Finsupp.single s m = m • Finsupp.single s (1 : ℤ) from by simp, map_zsmul, map_zsmul,
      LinearMap.smul_apply]

omit [ContinuousMul G] in
/-- The extensions compose. -/
theorem extend_extend {j k l : ℕ} (f : (Normal G k →₀ ℤ) →ₗ[ℤ] (Normal G l →₀ ℤ))
    (g : (Normal G j →₀ ℤ) →ₗ[ℤ] (Normal G k →₀ ℤ)) (c : Normal G j →₀ B.X q) :
    extend B f (extend B g c) = extend B (f ∘ₗ g) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp only [map_add, hv, hw]
  | single s b => rw [extend_single, extend_spread, extend_single, LinearMap.comp_apply]

omit [ContinuousMul G] in
/-- The coefficients of an extension stay in a submodule. -/
theorem extend_apply_mem {j k : ℕ} (f : (Normal G j →₀ ℤ) →ₗ[ℤ] (Normal G k →₀ ℤ))
    (P : Submodule R (B.X q)) (c : Normal G j →₀ B.X q) (hc : ∀ s, c s ∈ P) (t : Normal G k) :
    extend B f c t ∈ P := by
  rw [extend, Finsupp.lsum_apply, Finsupp.sum, Finsupp.finsetSum_apply]
  refine sum_mem fun s _ => ?_
  induction f (Finsupp.single s 1) using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw =>
    rw [map_add, LinearMap.add_apply, Finsupp.add_apply]
    exact P.add_mem hv hw
  | single u m =>
    rw [spread_single, Finsupp.smul_apply]
    refine zsmul_mem ?_ m
    classical
    rw [Finsupp.single_apply]
    split_ifs
    · exact hc s
    · exact P.zero_mem

omit [ContinuousMul G] in
/-- A combination with coefficients in a range lifts. -/
theorem exists_mapRange_eq {j : ℕ} {V : Type u} [AddCommGroup V] [Module R V]
    (f : V →ₗ[R] B.X q) (c : Normal G j →₀ B.X q) (hc : ∀ s, c s ∈ LinearMap.range f) :
    ∃ w : Normal G j →₀ V, Finsupp.mapRange.linearMap f w = c := by
  choose v hv using hc
  refine ⟨∑ s ∈ c.support, Finsupp.single s (v s), ?_⟩
  rw [map_sum]
  simp only [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, hv]
  exact Finsupp.sum_single c

end Coefficients

variable (ρ : G →* End B)

/-- The boundary in the direction of the simplices. -/
def twistedD (j q : ℕ) : (Normal G (j + 1) →₀ B.X q) →ₗ[R] (Normal G j →₀ B.X q) :=
  Finsupp.lsum R fun s => ∑ i : Fin (j + 2), (-1 : ℤ) ^ (i : ℕ) •
    (Finsupp.lsingle (normalFace i s.1) ∘ₗ
      ((ρ (vertex ((TopCat.toSSet.obj (TopCat.of G)).δ i s.1))).f q).hom)

/-- The boundary in the direction of the simplices, on one simplex. -/
theorem twistedD_single {j q : ℕ} (s : Normal G (j + 1)) (b : B.X q) :
    twistedD B ρ j q (Finsupp.single s b) = ∑ i : Fin (j + 2), (-1 : ℤ) ^ (i : ℕ) •
      Finsupp.single (normalFace i s.1)
        ((ρ (vertex ((TopCat.toSSet.obj (TopCat.of G)).δ i s.1))).f q b) := by
  rw [twistedD, Finsupp.lsum_single, LinearMap.sum_apply]
  rfl

omit [Group G] [ContinuousMul G] in
/-- The boundary of the chain of a simplex. -/
theorem d_simplexChain {j : ℕ} (s : Simplex G (j + 1)) :
    ((chains R G).d (j + 1) j).hom (TopCat.simplexChain R s) =
      ∑ i : Fin (j + 2), (-1 : ℤ) ^ (i : ℕ) •
        TopCat.simplexChain R ((TopCat.toSSet.obj (TopCat.of G)).δ i s) := by
  refine (congr(ModuleCat.Hom.hom $(SSet.ιChainComplex_d (X := TopCat.toSSet.obj (TopCat.of G))
    (R := ModuleCat.of R R) s) (1 : R))).trans ?_
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  rfl

variable (G) in
/-- The component of bidegree `(j, q)`. -/
def component {j q n : ℕ} (h : j + q = n) : Chains G B n →ₗ[R] (Normal G j →₀ B.X q) :=
  DirectSum.component R {x : ℕ × ℕ // x.1 + x.2 = n} (fun x => Normal G x.1.1 →₀ B.X x.1.2)
    ⟨(j, q), h⟩

variable (G) in
/-- The inclusion of the part of bidegree `(j, q)`. -/
def embed {j q n : ℕ} (h : j + q = n) : (Normal G j →₀ B.X q) →ₗ[R] Chains G B n :=
  lof R {x : ℕ × ℕ // x.1 + x.2 = n} (fun x => Normal G x.1.1 →₀ B.X x.1.2) ⟨(j, q), h⟩

omit [ContinuousMul G] in
/-- The component of the included part. -/
theorem component_embed {j q n : ℕ} (h : j + q = n) (c : Normal G j →₀ B.X q) :
    component G B h (embed G B h c) = c :=
  DirectSum.component.lof_self (R := R)
    (M := fun x : {x : ℕ × ℕ // x.1 + x.2 = n} => Normal G x.1.1 →₀ B.X x.1.2) ⟨(j, q), h⟩ c

omit [ContinuousMul G] in
/-- Another component of the included part vanishes. -/
theorem component_embed_of_ne {j q k l n : ℕ} (h : j + q = n) (h' : k + l = n) (hne : j ≠ k)
    (c : Normal G j →₀ B.X q) : component G B h' (embed G B h c) = 0 := by
  rw [component, embed, DirectSum.component.of, dif_neg]
  intro e
  exact hne (Prod.ext_iff.1 (Subtype.ext_iff.1 e)).1

omit [ContinuousMul G] in
/-- A chain with all components zero is zero. -/
theorem eq_of_component_eq {n : ℕ} {x y : Chains G B n}
    (h : ∀ {j q : ℕ} (h : j + q = n), component G B h x = component G B h y) : x = y :=
  DirectSum.ext_component R fun i => h i.2

/-- The components of a differential. -/
theorem component_d {n J Q : ℕ} (h : J + Q = n) (x : Chains G B (n + 1)) :
    component G B h (d B ρ n x) =
      twistedD B ρ J Q (component G B (show J + 1 + Q = n + 1 by omega) x) +
        (-1 : R) ^ J • Finsupp.mapRange.linearMap (B.d (Q + 1) Q).hom
          (component G B (show J + (Q + 1) = n + 1 by omega) x) := by
  suffices key : component G B h ∘ₗ d B ρ n =
      twistedD B ρ J Q ∘ₗ component G B (show J + 1 + Q = n + 1 by omega) +
        (-1 : R) ^ J • (Finsupp.mapRange.linearMap (B.d (Q + 1) Q).hom ∘ₗ
          component G B (show J + (Q + 1) = n + 1 by omega)) from congr($key x)
  refine chains_ext B fun {j q} hn s b => ?_
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, d_single, map_add,
    map_smul]
  have hs : single B hn s b = embed G B hn (Finsupp.single s b) := rfl
  rw [hs]
  congr 1
  · rcases j with _ | j
    · rw [(chains R G).shape 0 (0 - 1) (by simp),
        component_embed_of_ne B hn _ (show (0 : ℕ) ≠ J + 1 by omega)]
      simp
    · rw [show ((chains R G).d (j + 1) (j + 1 - 1)).hom (TopCat.simplexChain R s.1) = _ from
        d_simplexChain s.1, map_sum, LinearMap.sum_apply, map_sum]
      simp only [map_zsmul, LinearMap.smul_apply]
      by_cases hj : j = J
      · subst hj
        obtain rfl : q = Q := by omega
        rw [component_embed, twistedD_single]
        refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
        rw [clsZero_of_eq B ρ (show j + 1 - 1 + q = n by omega)]
        erw [clsChain_simplexChain]
        exact component_embed B h _
      · rw [component_embed_of_ne B hn _ (show j + 1 ≠ J + 1 by omega), map_zero]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [clsZero_of_eq B ρ (show j + 1 - 1 + q = n by omega)]
        erw [clsChain_simplexChain]
        refine smul_eq_zero_of_right _ ?_
        exact component_embed_of_ne B (show j + q = n by omega) h hj _
  · rcases q with _ | q
    · rw [B.shape 0 (0 - 1) (by simp),
        component_embed_of_ne B hn _ (show j ≠ J by omega)]
      simp
    · rw [clsZero_of_eq B ρ (show j + (q + 1 - 1) = n by omega), clsChain_simplexChain, cls_normal]
      by_cases hj : j = J
      · subst hj
        obtain rfl : q = Q := by omega
        rw [component_embed, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single]
        exact congrArg _ (component_embed B h _)
      · rw [component_embed_of_ne B hn _ hj, map_zero]
        refine smul_eq_zero_of_right _ ?_ |>.trans (smul_zero _).symm
        exact component_embed_of_ne B (show j + q = n by omega) h hj _

variable (G) in
/-- Chains without components of simplicial degree `m` and more. -/
def BelowDegree (m : ℕ) {n : ℕ} (x : Chains G B n) : Prop :=
  ∀ {j q : ℕ} (h : j + q = n), m ≤ j → component G B h x = 0

variable (G) in
/-- The normal simplex of dimension zero. -/
def point : Normal G 0 := normalise (oneSimplex G 0)

/-- The inclusion of `B` as a component. -/
theorem incl_eq_embed {n : ℕ} (b : B.X n) :
    (incl B ρ).f n b = embed G B (zero_add n) (Finsupp.single (point G) b) := by
  rw [incl_apply, oneChain, clsChain_simplexChain]
  show embed G B (zero_add n) (Finsupp.single (point G) ((ρ (vertex (oneSimplex G 0))).f n b)) = _
  rw [show vertex (oneSimplex G 0) = 1 from rfl, rho_one_apply]

/-- Reading off the coefficient at the point. -/
def coefficient (n : ℕ) : Chains G B n →ₗ[R] B.X n :=
  Finsupp.lapply (point G) ∘ₗ component G B (zero_add n)

/-- Reading off the coefficient inverts the inclusion. -/
theorem coefficient_incl (n : ℕ) (b : B.X n) : coefficient B n ((incl B ρ).f n b) = b := by
  rw [incl_eq_embed, coefficient, LinearMap.comp_apply, component_embed, Finsupp.lapply_apply,
    Finsupp.single_eq_same]

/-- A chain in simplicial degree zero comes from `B`. -/
theorem eq_incl_of_belowDegree_one {n : ℕ} {x : Chains G B n} (hx : BelowDegree G B 1 x) :
    x = (incl B ρ).f n (coefficient B n x) := by
  refine eq_of_component_eq B fun {j q} h => ?_
  rw [incl_eq_embed]
  rcases j with _ | j
  · obtain rfl : q = n := by omega
    rw [component_embed]
    refine Finsupp.ext fun s => ?_
    rw [Subsingleton.elim s (point G), Finsupp.single_eq_same]
    rfl
  · rw [hx h (by omega), component_embed_of_ne B _ _ (by omega)]

/-- Elements joined to `1` act as the identity on homology. -/
def IsIsotopyInvariant : Prop :=
  ∀ g : G, Joined 1 g → ∀ (q : ℕ) (z : B.X q), (B.d q (q - 1)).hom z = 0 →
    ∃ w, (B.d (q + 1) q).hom w = (ρ g).f q z - z

omit [ContinuousMul G] in
/-- The vertex of a face of a normal simplex is joined to `1`. -/
theorem joined_vertex_face {j : ℕ} (s : Normal G (j + 1)) (i : Fin (j + 2)) :
    Joined 1 (vertex ((TopCat.toSSet.obj (TopCat.of G)).δ i s.1)) := by
  have : PathConnectedSpace (stdSimplex ℝ (Fin (j + 1 + 1))) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_stdSimplex _)
  have h : Joined (vertex s.1) (vertex ((TopCat.toSSet.obj (TopCat.of G)).δ i s.1)) :=
    ⟨(PathConnectedSpace.somePath _ _).map (map_continuous
      (TopCat.toSSetObjEquiv (TopCat.of G) _ s.1))⟩
  rwa [s.2] at h

variable (hiso : IsIsotopyInvariant B ρ)

include hiso in
/-- On cycles the twisted boundary is the untwisted one up to boundaries. -/
theorem twistedD_sub_extend_mem {j q : ℕ} (c : Normal G (j + 1) →₀ B.X q)
    (hc : ∀ s, (B.d q (q - 1)).hom (c s) = 0) (t : Normal G j) :
    (twistedD B ρ j q c - extend B (normalD j) c) t ∈ LinearMap.range (B.d (q + 1) q).hom := by
  rw [← Finsupp.sum_single c, map_finsuppSum, map_finsuppSum, Finsupp.sum, Finsupp.sum,
    ← Finset.sum_sub_distrib, Finsupp.finsetSum_apply]
  refine sum_mem fun s _ => ?_
  rw [twistedD_single, extend_single, normalD_single, map_sum, LinearMap.sum_apply,
    ← Finset.sum_sub_distrib, Finsupp.finsetSum_apply]
  refine sum_mem fun i _ => ?_
  rw [map_zsmul, LinearMap.smul_apply, spread_single, one_smul, ← smul_sub, Finsupp.smul_apply,
    ← Finsupp.single_sub]
  refine zsmul_mem ?_ _
  classical
  rw [Finsupp.single_apply]
  split_ifs
  · exact hiso _ (joined_vertex_face s i) q _ (hc s)
  · exact Submodule.zero_mem _

variable (hac : IsAcyclicNormalChains G)

include hiso hac in
/-- The top component of a chain with boundary in degree zero can be removed by a boundary. -/
theorem exists_lower {n J : ℕ} (x : Chains G B (n + 1)) (hdx : BelowDegree G B 1 (d B ρ n x))
    (hx : BelowDegree G B (J + 2) x) :
    ∃ y : Chains G B (n + 2), BelowDegree G B (J + 1) (x - d B ρ (n + 1) y) := by
  by_cases hJ : n < J
  · exact ⟨0, fun {j q} h hj => by omega⟩
  obtain ⟨q, hq⟩ : ∃ q, J + q = n := ⟨n - J, by omega⟩
  obtain ⟨S, hS⟩ := exists_normal_contraction hac
  set P := LinearMap.range (B.d (q + 1) q).hom with hP
  set c := component G B (show J + 1 + q = n + 1 by omega) x with hc
  have hsq : ∀ (k : ℕ), (-1 : R) ^ k * (-1) ^ k = 1 := fun k => by
    rw [← mul_pow]
    simp
  have hcyc : ∀ s, (B.d q (q - 1)).hom (c s) = 0 := fun s => by
    rcases q with _ | q
    · rw [B.shape 0 (0 - 1) (by simp)]
      rfl
    · have e := component_d B ρ (show J + 1 + q = n by omega) x
      rw [hdx _ (by omega), hx _ (by omega), map_zero, zero_add] at e
      have e' := congrArg (((-1 : R) ^ (J + 1)) • ·) e
      simp only [smul_zero, smul_smul, hsq, one_smul] at e'
      exact congr($e' s).symm
  -- the untwisted boundary of the top component has coefficients in boundaries
  have hun : ∀ t, extend B (normalD J) c t ∈ P := fun t => by
    rcases J with _ | J
    · rw [normalD_zero, show extend B (0 : _ →ₗ[ℤ] Normal G 0 →₀ ℤ) c = 0 by
        ext s; simp [extend]]
      exact P.zero_mem
    · have e := component_d B ρ hq x
      rw [hdx _ (by omega)] at e
      have h1 : twistedD B ρ (J + 1) q c t ∈ P := by
        rw [eq_neg_of_add_eq_zero_left e.symm, Finsupp.neg_apply, Finsupp.smul_apply]
        exact P.neg_mem (P.smul_mem _ ⟨_, rfl⟩)
      have h2 := P.sub_mem h1 (twistedD_sub_extend_mem B ρ hiso c hcyc t)
      rwa [Finsupp.sub_apply, sub_sub_cancel] at h2
  set e := extend B (S (J + 1)) c with he
  have hecyc : ∀ s, (B.d q (q - 1)).hom (e s) = 0 := fun s =>
    extend_apply_mem B (S (J + 1)) (LinearMap.ker (B.d q (q - 1)).hom) c hcyc s
  have hsplit : c = extend B (normalD (J + 1)) e + extend B (S J) (extend B (normalD J) c) := by
    rw [he, extend_extend, extend_extend]
    conv_lhs => rw [← Finsupp.sum_single c]
    rw [extend, extend, Finsupp.lsum_apply, Finsupp.lsum_apply, ← Finsupp.sum_add]
    refine Finsupp.sum_congr fun s _ => ?_
    rw [← LinearMap.add_apply, ← map_add]
    simp only [LinearMap.comp_apply, hS J (Finsupp.single s 1), spread_single, one_smul]
  have hr : ∀ t, (c - twistedD B ρ (J + 1) q e) t ∈ P := fun t => by
    have h1 := extend_apply_mem B (S J) P _ hun t
    have h2 := twistedD_sub_extend_mem B ρ hiso e hecyc t
    have h3 := P.sub_mem h1 h2
    convert h3 using 1
    conv_lhs => rw [hsplit]
    simp only [Finsupp.sub_apply, Finsupp.add_apply]
    abel
  obtain ⟨w, hw⟩ := exists_mapRange_eq B _ _ hr
  refine ⟨embed G B (show J + 2 + q = n + 2 by omega) e +
    (-1 : R) ^ (J + 1) • embed G B (show J + 1 + (q + 1) = n + 2 by omega) w, fun {j k} h hj => ?_⟩
  rw [map_sub, component_d B ρ h]
  simp only [map_add, map_smul]
  rcases eq_or_lt_of_le hj with rfl | hlt
  · obtain rfl : k = q := by omega
    rw [component_embed, component_embed, component_embed_of_ne B _ _ (by omega),
      component_embed_of_ne B _ _ (by omega), map_zero, map_zero, smul_zero, add_zero, zero_add, smul_smul,
      hsq, one_smul, hw, ← hc]
    abel
  · rw [hx h hlt, component_embed_of_ne B _ _ (show J + 2 ≠ j + 1 by omega),
      component_embed_of_ne B _ _ (show J + 1 ≠ j + 1 by omega),
      component_embed_of_ne B _ _ (show J + 1 ≠ j by omega), map_zero, map_zero, smul_zero, add_zero,
      add_zero, zero_add, zero_sub, neg_eq_zero]
    refine smul_eq_zero_of_right _ ?_
    by_cases hj2 : j = J + 2
    · subst hj2
      obtain rfl : q = k + 1 := by omega
      rw [component_embed]
      exact Finsupp.ext fun s => hecyc s
    · rw [component_embed_of_ne B _ _ (Ne.symm hj2), map_zero]

include hiso hac in
/-- A chain with boundary in simplicial degree zero is homologous to one there. -/
theorem exists_belowDegree_one {n : ℕ} (x : Chains G B (n + 1))
    (hdx : BelowDegree G B 1 (d B ρ n x)) :
    ∃ y : Chains G B (n + 2), BelowDegree G B 1 (x - d B ρ (n + 1) y) := by
  suffices key : ∀ (J : ℕ) (x : Chains G B (n + 1)), BelowDegree G B (J + 1) x →
      BelowDegree G B 1 (d B ρ n x) →
        ∃ y : Chains G B (n + 2), BelowDegree G B 1 (x - d B ρ (n + 1) y) from
    key (n + 1) x (fun h hj => by omega) hdx
  intro J
  induction J with
  | zero => exact fun x hx _ => ⟨0, fun {j q} h hj => by rw [map_zero, sub_zero]; exact hx h hj⟩
  | succ J ih =>
    intro x hx hdx
    obtain ⟨y, hy⟩ := exists_lower B ρ hiso hac x hdx hx
    obtain ⟨y', hy'⟩ := ih _ hy (by
      rw [map_sub, show d B ρ n (d B ρ (n + 1) y) = 0 from congr($(d_comp_d B ρ n) y), sub_zero]
      exact hdx)
    exact ⟨y + y', by rw [map_add, ← sub_sub]; exact hy'⟩

include hiso hac in
/-- A complex of projective modules with an isotopy invariant action is a deformation retract of
its translation model, if the chains of normal simplices are acyclic. -/
theorem exists_retraction [∀ n, Module.Projective R (B.X n)] :
    ∃ r : model B ρ ⟶ B, incl B ρ ≫ r = 𝟙 B ∧ Nonempty (Homotopy (r ≫ incl B ρ) (𝟙 _)) := by
  classical
  have hF : ∀ j q, Module.Projective R (Normal G j →₀ B.X q) := fun j q =>
    Module.Projective.of_equiv (finsuppLequivDFinsupp R).symm
  have : ∀ n, Module.Projective R ((model B ρ).X n) := fun n => by
    have : ∀ x : {x : ℕ × ℕ // x.1 + x.2 = n}, Module.Projective R (Normal G x.1.1 →₀ B.X x.1.2) :=
      fun x => hF _ _
    exact inferInstanceAs (Module.Projective R (Chains G B n))
  have hl : ∀ n b, coefficient B n ((incl B ρ).f n b) = b := coefficient_incl B ρ
  refine exists_contraction (i := incl B ρ) (fun n => coefficient B n) hl
    (fun n (x : Chains G B n) hdx => ?_) (fun n b hb => ?_)
  · have hx : ∃ y, BelowDegree G B 1 (x - d B ρ n y) := by
      rcases n with _ | n
      · exact ⟨0, fun h hj => by omega⟩
      · refine exists_belowDegree_one B ρ hiso hac x ?_
        rw [show d B ρ n x = 0 from (congr($(model_d B ρ n) x)).symm.trans hdx]
        exact fun _ _ => map_zero _
    obtain ⟨y, hy⟩ := hx
    have e : ((model B ρ).d (n + 1) n).hom y = d B ρ n y := congr($(model_d B ρ n) y)
    refine ⟨coefficient B n (x - d B ρ n y), y, ?_, ?_⟩
    · apply injective_of_retraction (i := incl B ρ) (fun n => coefficient B n) hl
      rw [map_zero, ← d_hom_apply]
      erw [← eq_incl_of_belowDegree_one B ρ hy]
      rw [← e]
      exact (map_sub _ _ _).trans
        ((congrArg₂ (· - ·) hdx (d_d (model B ρ) _ _ _ y)).trans (sub_zero _))
    · rw [e]
      erw [← eq_incl_of_belowDegree_one B ρ hy]
      exact (sub_add_cancel x _).symm
  · rintro ⟨(y : Chains G B (n + 1)), hy⟩
    have hdy : BelowDegree G B 1 (d B ρ n y) := fun {j q} h hj => by
      rw [show d B ρ n y = (incl B ρ).f n b from (congr($(model_d B ρ n) y)).symm.trans hy,
        incl_eq_embed, component_embed_of_ne B _ _ (by omega)]
    obtain ⟨z, hz⟩ := exists_belowDegree_one B ρ hiso hac y hdy
    refine ⟨coefficient B (n + 1) (y - d B ρ (n + 1) z), ?_⟩
    apply injective_of_retraction (i := incl B ρ) (fun n => coefficient B n) hl
    rw [← d_hom_apply]
    erw [← eq_incl_of_belowDegree_one B ρ hz]
    rw [← model_d B ρ (n + 1)]
    exact (map_sub _ _ _).trans
      ((congrArg₂ (· - ·) hy (d_d (model B ρ) _ _ _ z)).trans (sub_zero _))

end FieldTheoryResults.BlobAction.Translation

end
