import Canon.AlgebraicGeometry.Adic.AdicSpace
import Canon.AlgebraicGeometry.Adic.AdicSpace.StalkValuation.Milestone
import Canon.Lemmas.AdicSpace.DiscreteField
import Mathlib.AlgebraicGeometry.StructureSheaf
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Huber pairs on discrete rings are sheafy

For a discrete ring `A` the ring `A⟨T/s⟩` is `A[1/s]` with the discrete topology. Every prime
`𝔭` gives the point `𝔭` with trivial valuation of `Spa(A, A⁺)`, which lies in `U(T/s)` exactly
when `s ∉ 𝔭`. So the components of a section of the structure presheaf of `Spa(A, A⁺)` are
sections of the structure sheaf of `Spec A` over basic opens, compatible with restriction, and
they glue as these do.

* `Spa.DiscreteRing.isSheafy`: every Huber pair on a discrete ring is sheafy.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry PrimeSpectrum

universe u

set_option backward.isDefEq.respectTransparency.types false

namespace Spa.DiscreteRing

variable {A : Type u} [CommRing A] [TopologicalSpace A]

/-- A rational subset is open. -/
theorem isOpen_rationalOpen (P : HuberPair A) (T : Finset A) (s : A) :
    IsOpen (rationalOpen P T s) := by
  have hset : rationalOpen P T s =
      {x : Spa P | x.1.vle s s ∧ ¬ x.1.vle s 0} ∩
        ⋂ t ∈ T, {x : Spa P | x.1.vle t s ∧ ¬ x.1.vle s 0} := by
    ext x
    simp only [rationalOpen, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨⟨(x.1.vle_total s s).elim id id, h.2⟩, fun t ht => ⟨h.1 t ht, h.2⟩⟩,
      fun h => ⟨fun t ht => (h.2 t ht).1, h.1.2⟩⟩
  rw [hset]
  exact IsOpen.inter (TopologicalSpace.GenerateOpen.basic _ ⟨(s, s), rfl⟩)
    (isOpen_biInter_finset fun t _ => TopologicalSpace.GenerateOpen.basic _ ⟨(t, s), rfl⟩)

variable [DiscreteTopology A]

/-- The inverse of `A(T/s) → A⟨T/s⟩`: a discrete ring is its own completion. -/
def ofCompleted (p : RationalPresentation A) : p.CompletedRing →+* p.AwayRing :=
  UniformSpace.Completion.extensionHom (RingHom.id p.AwayRing) continuous_id

/-- `ofCompleted` is a left inverse of `A(T/s) → A⟨T/s⟩`. -/
theorem ofCompleted_coe (p : RationalPresentation A) (z : p.AwayRing) :
    ofCompleted p (z : p.CompletedRing) = z :=
  UniformSpace.Completion.extensionHom_coe _ _ _

/-- `ofCompleted` is a right inverse of `A(T/s) → A⟨T/s⟩`. -/
theorem coe_ofCompleted (p : RationalPresentation A) (z : p.CompletedRing) :
    ((ofCompleted p z : p.AwayRing) : p.CompletedRing) = z := by
  induction z using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq ((UniformSpace.Completion.continuous_coe _).comp
      UniformSpace.Completion.continuous_extension) continuous_id
  | ih a => rw [ofCompleted_coe]

/-- Over a discrete ring every completed rational localisation is discrete. -/
instance discreteTopology_completedRing (p : RationalPresentation A) :
    DiscreteTopology p.CompletedRing :=
  DiscreteTopology.of_continuous_injective UniformSpace.Completion.continuous_extension
    (f := ofCompleted p) (Function.LeftInverse.injective (coe_ofCompleted p))

/-- The sections of the structure sheaf of `Spec A` over an open. -/
abbrev specSections (U : Opens (PrimeSpectrum A)) : Type u :=
  (Spec.structureSheaf A).obj.obj (op U)

/-- Restriction of sections of the structure sheaf of `Spec A`. -/
abbrev res {U V : Opens (PrimeSpectrum A)} (h : V ≤ U) : specSections U →+* specSections V :=
  ((Spec.structureSheaf A).obj.map (homOfLE h).op).hom

omit [TopologicalSpace A] [DiscreteTopology A] in
/-- Restriction of sections of `Spec A` is transitive. -/
theorem res_res {U V W : Opens (PrimeSpectrum A)} (h : V ≤ U) (h' : W ≤ V)
    (z : specSections U) : res h' (res h z) = res (h'.trans h) z :=
  (ConcreteCategory.congr_hom
    ((Spec.structureSheaf A).obj.map_comp (homOfLE h).op (homOfLE h').op) z).symm

omit [TopologicalSpace A] [DiscreteTopology A] in
/-- Restriction fixes the sections given by elements of `A`. -/
theorem res_algebraMap {U V : Opens (PrimeSpectrum A)} (h : V ≤ U) (a : A) :
    res h (algebraMap A (specSections U) a) = algebraMap A (specSections V) a :=
  rfl

/-- `A⟨T/s⟩ = A[1/s]` is the ring of sections of `Spec A` over the basic open of `s`. -/
def toSpec (p : RationalPresentation A) :
    p.CompletedRing ≃+* specSections (basicOpen p.s : Opens (PrimeSpectrum A)) :=
  (RingEquiv.ofBijective (ofCompleted p)
    ⟨Function.LeftInverse.injective (coe_ofCompleted p), fun z => ⟨z, ofCompleted_coe p z⟩⟩).trans
    (IsLocalization.algEquiv (Submonoid.powers p.s) (Localization.Away p.s)
      (specSections (basicOpen p.s : Opens (PrimeSpectrum A)))).toRingEquiv

/-- `toSpec` is a map over `A`. -/
theorem toSpec_toCompletedRing (p : RationalPresentation A) (a : A) :
    toSpec p (p.toCompletedRing a) = algebraMap A _ a := by
  change (IsLocalization.algEquiv (Submonoid.powers p.s) (Localization.Away p.s)
      (specSections (basicOpen p.s : Opens (PrimeSpectrum A))))
    (ofCompleted p ((algebraMap A p.AwayRing a : p.AwayRing) : p.CompletedRing)) = _
  rw [ofCompleted_coe]
  exact AlgEquiv.commutes _ a

/-- The trivial valuation at a prime of a discrete ring, a point of `Spa(A, A⁺)`. -/
def primePoint (P : HuberPair A) (𝔭 : PrimeSpectrum A) : Spa P :=
  ⟨DiscreteField.trivialRel
      ((algebraMap (A ⧸ 𝔭.asIdeal) (FractionRing (A ⧸ 𝔭.asIdeal))).comp
        (Ideal.Quotient.mk 𝔭.asIdeal)),
    fun _ => isOpen_discrete _, fun _ _ h => by
      rw [map_one] at h
      exact (one_ne_zero h).elim⟩

/-- The support of the point at `𝔭` is `𝔭`. -/
theorem primePoint_vle_zero_iff (P : HuberPair A) (𝔭 : PrimeSpectrum A) (a : A) :
    (primePoint P 𝔭).1.vle a 0 ↔ a ∈ 𝔭.asIdeal := by
  have key : ((algebraMap (A ⧸ 𝔭.asIdeal) (FractionRing (A ⧸ 𝔭.asIdeal))).comp
      (Ideal.Quotient.mk 𝔭.asIdeal)) a = 0 ↔ a ∈ 𝔭.asIdeal := by
    rw [RingHom.comp_apply, ← map_zero (algebraMap (A ⧸ 𝔭.asIdeal)
      (FractionRing (A ⧸ 𝔭.asIdeal))), (IsFractionRing.injective _ _).eq_iff,
      Ideal.Quotient.eq_zero_iff_mem]
  exact ⟨fun h => key.1 (h (map_zero _)), fun h _ => key.2 h⟩

/-- The point at `𝔭` lies in `U(T/s)` exactly when `s ∉ 𝔭`. -/
theorem mem_rationalOpen_primePoint (P : HuberPair A) (𝔭 : PrimeSpectrum A) (T : Finset A)
    (s : A) : primePoint P 𝔭 ∈ rationalOpen P T s ↔ 𝔭 ∈ basicOpen s := by
  change (_ ∧ _) ↔ _
  rw [mem_basicOpen, primePoint_vle_zero_iff]
  refine ⟨fun h => h.2, fun h => ⟨fun t _ h0 => ?_, h⟩⟩
  rw [RingHom.comp_apply, ← map_zero (algebraMap (A ⧸ 𝔭.asIdeal)
    (FractionRing (A ⧸ 𝔭.asIdeal))), (IsFractionRing.injective _ _).eq_iff,
    Ideal.Quotient.eq_zero_iff_mem] at h0
  exact absurd h0 h

/-- A smaller rational subset has the smaller basic open. -/
theorem basicOpen_le (P : HuberPair A) {p q : RationalPresentation A}
    (h : rationalOpen P q.T q.s ⊆ rationalOpen P p.T p.s) :
    (basicOpen q.s : Opens (PrimeSpectrum A)) ≤ basicOpen p.s := fun 𝔭 h𝔭 =>
  (mem_rationalOpen_primePoint P 𝔭 p.T p.s).1
    (h ((mem_rationalOpen_primePoint P 𝔭 q.T q.s).2 h𝔭))

/-- A map out of `A⟨T/s⟩` is determined on `A`. -/
theorem hom_ext {R : Type*} [CommRing R] (p : RationalPresentation A)
    {φ ψ : p.CompletedRing →+* R}
    (h : φ.comp p.toCompletedRing = ψ.comp p.toCompletedRing) : φ = ψ := by
  have h' : φ.comp UniformSpace.Completion.coeRingHom = ψ.comp UniformSpace.Completion.coeRingHom :=
    @IsLocalization.ringHom_ext A _ (Submonoid.powers p.s) p.AwayRing _ _
      (inferInstanceAs (IsLocalization (Submonoid.powers p.s) (Localization.Away p.s))) R _ _ _ h
  ext z
  rw [← coe_ofCompleted p z]
  exact RingHom.congr_fun h' (ofCompleted p z)

/-- The restriction `A⟨T/s⟩ → A⟨T'/s'⟩` read on `Spec A`. -/
def refine' (P : HuberPair A) {p q : RationalPresentation A}
    (h : rationalOpen P q.T q.s ⊆ rationalOpen P p.T p.s) : p.CompletedRing →+* q.CompletedRing :=
  (toSpec q).symm.toRingHom.comp ((res (basicOpen_le P h)).comp (toSpec p).toRingHom)

/-- `refine'` is a map over `A`. -/
theorem refine'_comp (P : HuberPair A) {p q : RationalPresentation A}
    (h : rationalOpen P q.T q.s ⊆ rationalOpen P p.T p.s) :
    (refine' P h).comp p.toCompletedRing = q.toCompletedRing := by
  ext a
  change (toSpec q).symm (res (basicOpen_le P h) (toSpec p (p.toCompletedRing a))) = _
  rw [toSpec_toCompletedRing, res_algebraMap, RingEquiv.symm_apply_eq, toSpec_toCompletedRing]

/-- The components of a section are compatible on `Spec A`. -/
theorem res_component (P : HuberPair A) {W : Set (Spa P)} (f : structureSections P W)
    (p q : {p : RationalPresentation A // rationalOpen P p.T p.s ⊆ W})
    (h : rationalOpen P q.1.T q.1.s ⊆ rationalOpen P p.1.T p.1.s) :
    res (basicOpen_le P h) (toSpec p.1 (f.1 p)) = toSpec q.1 (f.1 q) := by
  have h1 := f.2 p q h (refine' P h) continuous_of_discreteTopology (refine'_comp P h)
  rw [← h1]
  exact ((toSpec q.1).apply_symm_apply _).symm

section Gluing

variable (P : HuberPair A) {ι : Type u} (U : ι → Opens (Spa P))

/-- The rational subsets of `U(p)` lying in one of the members of a cover. -/
abbrev Piece (p : RationalPresentation A) : Type u :=
  {k : ι × RationalPresentation A //
    rationalOpen P k.2.T k.2.s ⊆ U k.1 ∧ rationalOpen P k.2.T k.2.s ⊆ rationalOpen P p.T p.s}

/-- A piece of `U(p)` has a smaller basic open. -/
theorem piece_le (p : RationalPresentation A) (k : Piece P U p) :
    (basicOpen k.1.2.s : Opens (PrimeSpectrum A)) ≤ basicOpen p.s :=
  basicOpen_le P k.2.2

/-- The pieces of `U(p)` cover its basic open. -/
theorem basicOpen_le_iSup_piece (p : RationalPresentation A)
    (hp : rationalOpen P p.T p.s ⊆ ((⨆ i, U i : Opens (Spa P)) : Set (Spa P))) :
    (basicOpen p.s : Opens (PrimeSpectrum A)) ≤
      ⨆ k : Piece P U p, (basicOpen k.1.2.s : Opens (PrimeSpectrum A)) := fun 𝔭 h𝔭 => by
  have hx := (mem_rationalOpen_primePoint P 𝔭 p.T p.s).2 h𝔭
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hp hx)
  obtain ⟨q, hxq, hq⟩ := StalkValuation.H_basis_holds P ((U i : Set (Spa P)) ∩
    rationalOpen P p.T p.s) ((U i).isOpen.inter (isOpen_rationalOpen P p.T p.s)) _ ⟨hi, hx⟩
  exact Opens.mem_iSup.2 ⟨⟨(i, q), hq.trans Set.inter_subset_left,
    hq.trans Set.inter_subset_right⟩, (mem_rationalOpen_primePoint P 𝔭 q.T q.s).1 hxq⟩

variable {U}

/-- The part of a family of sections on the piece `k` of `U(p)`. -/
abbrev part (f : ∀ i, structureSections P (U i : Set (Spa P))) (p : RationalPresentation A)
    (k : Piece P U p) : specSections (basicOpen k.1.2.s : Opens (PrimeSpectrum A)) :=
  toSpec k.1.2 ((f k.1.1).1 ⟨k.1.2, k.2.1⟩)

/-- Sections that agree on the overlaps glue over each rational subset of the union. -/
theorem existsUnique_component (f : ∀ i, structureSections P (U i : Set (Spa P)))
    (hf : ∀ i j, structureSections.restrict P (W' := (U i ⊓ U j : Opens (Spa P)))
        inf_le_left (f i) =
      structureSections.restrict P (W' := (U i ⊓ U j : Opens (Spa P))) inf_le_right (f j))
    (p : RationalPresentation A)
    (hp : rationalOpen P p.T p.s ⊆ ((⨆ i, U i : Opens (Spa P)) : Set (Spa P))) :
    ∃! z : specSections (basicOpen p.s : Opens (PrimeSpectrum A)),
      ∀ k : Piece P U p, res (piece_le P U p k) z = part P f p k := by
  classical
  refine (Spec.structureSheaf A).existsUnique_gluing'
    (fun k : Piece P U p => (basicOpen k.1.2.s : Opens (PrimeSpectrum A))) (basicOpen p.s)
    (fun k => homOfLE (piece_le P U p k)) (basicOpen_le_iSup_piece P U p hp)
    (part P f p) fun k l => ?_
  change res inf_le_left (part P f p k) = res inf_le_right (part P f p l)
  let r := StalkValuation.meet k.1.2 l.1.2 (StalkValuation.H_meet_isOpen_holds P k.1.2 l.1.2)
  have hr : rationalOpen P r.T r.s =
      rationalOpen P k.1.2.T k.1.2.s ∩ rationalOpen P l.1.2.T l.1.2.s :=
    StalkValuation.rationalOpen_meet P _ _ _
  have hrk : rationalOpen P r.T r.s ⊆ rationalOpen P k.1.2.T k.1.2.s :=
    hr.le.trans Set.inter_subset_left
  have hrl : rationalOpen P r.T r.s ⊆ rationalOpen P l.1.2.T l.1.2.s :=
    hr.le.trans Set.inter_subset_right
  have hle : (basicOpen k.1.2.s : Opens (PrimeSpectrum A)) ⊓ basicOpen l.1.2.s ≤
      basicOpen r.s := (basicOpen_mul _ _).ge
  have hk := res_component P (f k.1.1) ⟨k.1.2, k.2.1⟩ ⟨r, hrk.trans k.2.1⟩ hrk
  have hl := res_component P (f l.1.1) ⟨l.1.2, l.2.1⟩ ⟨r, hrl.trans l.2.1⟩ hrl
  have hi : rationalOpen P r.T r.s ⊆ ((U k.1.1 ⊓ U l.1.1 : Opens (Spa P)) : Set (Spa P)) :=
    fun x hx => ⟨k.2.1 (hrk hx), l.2.1 (hrl hx)⟩
  have he : (f k.1.1).1 ⟨r, hrk.trans k.2.1⟩ = (f l.1.1).1 ⟨r, hrl.trans l.2.1⟩ :=
    congrArg (fun g => g.1 ⟨r, hi⟩) (hf k.1.1 l.1.1)
  rw [he, ← hl] at hk
  have := congrArg (res hle) hk
  rwa [res_res, res_res] at this

/-- Families of continuous ring maps into the sections over the members of a cover, agreeing on
the overlaps, glue uniquely to a continuous ring map into the sections over the union. -/
theorem existsUnique_glue {R : Type u} [CommRing R] [TopologicalSpace R] (W : Opens (Spa P))
    (hUW : ∀ i, U i ≤ W) (hWU : W ≤ ⨆ i, U i)
    (s : ∀ i, {f : R →+* structureSections P (U i : Set (Spa P)) // Continuous f})
    (hs : ∀ x i j, structureSections.restrict P (W' := (U i ⊓ U j : Opens (Spa P)))
        inf_le_left ((s i).1 x) =
      structureSections.restrict P (W' := (U i ⊓ U j : Opens (Spa P))) inf_le_right ((s j).1 x)) :
    ∃! g : {f : R →+* structureSections P (W : Set (Spa P)) //
        Continuous f},
      ∀ i x, structureSections.restrict P (W' := (U i : Set (Spa P))) (hUW i) (g.1 x) =
        (s i).1 x := by
  let f : R → ∀ i, structureSections P (U i : Set (Spa P)) := fun x i => (s i).1 x
  have hf : ∀ x i j, structureSections.restrict P (W' := (U i ⊓ U j : Opens (Spa P)))
        inf_le_left (f x i) =
      structureSections.restrict P (W' := (U i ⊓ U j : Opens (Spa P))) inf_le_right (f x j) :=
    fun x i j => hs x i j
  choose z hz hzu using fun x
      (p : {p : RationalPresentation A //
        rationalOpen P p.T p.s ⊆ (W : Set (Spa P))}) =>
    existsUnique_component P (f x) (hf x) p.1 (p.2.trans hWU)
  let w : R → ∀ p : {p : RationalPresentation A //
      rationalOpen P p.T p.s ⊆ (W : Set (Spa P))}, p.1.CompletedRing :=
    fun x p => (toSpec p.1).symm (z x p)
  have hcompat : ∀ x, w x ∈ structureSections P (W : Set (Spa P)) := by
    intro x p q h φ _ hφ
    have hφ' : φ = refine' P h := hom_ext p.1 (hφ.trans (refine'_comp P h).symm)
    rw [hφ']
    change (toSpec q.1).symm (res _ (toSpec p.1 ((toSpec p.1).symm (z x p)))) = _
    rw [RingEquiv.apply_symm_apply]
    refine congrArg _ (hzu x q _ fun k => ?_)
    rw [res_res]
    exact hz x p ⟨k.1, k.2.1, k.2.2.trans h⟩
  let g : R →+* structureSections P (W : Set (Spa P)) :=
    { toFun := fun x => ⟨w x, hcompat x⟩
      map_one' := Subtype.ext <| funext fun p => by
        change (toSpec p.1).symm (z 1 p) = 1
        rw [RingEquiv.symm_apply_eq, map_one]
        refine (hzu 1 p 1 fun k => ?_).symm
        simp [part, f]
      map_mul' := fun x y => Subtype.ext <| funext fun p => by
        change (toSpec p.1).symm (z (x * y) p) =
          (toSpec p.1).symm (z x p) * (toSpec p.1).symm (z y p)
        rw [RingEquiv.symm_apply_eq, map_mul, RingEquiv.apply_symm_apply,
          RingEquiv.apply_symm_apply]
        refine (hzu (x * y) p _ fun k => ?_).symm
        rw [map_mul, hz x p k, hz y p k]
        simp [part, f]
      map_zero' := Subtype.ext <| funext fun p => by
        change (toSpec p.1).symm (z 0 p) = 0
        rw [RingEquiv.symm_apply_eq, map_zero]
        refine (hzu 0 p 0 fun k => ?_).symm
        simp [part, f]
      map_add' := fun x y => Subtype.ext <| funext fun p => by
        change (toSpec p.1).symm (z (x + y) p) =
          (toSpec p.1).symm (z x p) + (toSpec p.1).symm (z y p)
        rw [RingEquiv.symm_apply_eq, map_add, RingEquiv.apply_symm_apply,
          RingEquiv.apply_symm_apply]
        refine (hzu (x + y) p _ fun k => ?_).symm
        rw [map_add, hz x p k, hz y p k]
        simp [part, f] }
  have hg : Continuous g := by
    refine continuous_induced_rng.2 (continuous_pi fun p => ?_)
    obtain ⟨F, hF⟩ := (isCompact_basicOpen p.1.s).elim_finite_subcover
      (fun k : Piece P U p.1 =>
        ((basicOpen k.1.2.s : Opens (PrimeSpectrum A)) : Set (PrimeSpectrum A)))
      (fun k => Opens.isOpen _) (by
        rw [← Opens.coe_iSup]
        exact basicOpen_le_iSup_piece P U p.1 (p.2.trans hWU))
    refine continuous_def.2 fun S _ => isOpen_iff_mem_nhds.2 fun x hx => ?_
    have hopen : IsOpen (⋂ k ∈ F, {y : R | part P (f y) p.1 k = part P (f x) p.1 k}) := by
      refine isOpen_biInter_finset fun k _ => ?_
      have : Continuous fun y : R => (f y k.1.1).1 ⟨k.1.2, k.2.1⟩ :=
        (continuous_apply _).comp (continuous_subtype_val.comp (s k.1.1).2)
      exact (isOpen_discrete {w | toSpec k.1.2 w = part P (f x) p.1 k}).preimage this
    refine Filter.mem_of_superset (hopen.mem_nhds (by simp)) fun y hy => ?_
    have heq : z y p = z x p := by
      refine (Spec.structureSheaf A).eq_of_locally_eq'
        (fun k : F => (basicOpen k.1.1.2.s : Opens (PrimeSpectrum A))) (basicOpen p.1.s)
        (fun k => homOfLE (piece_le P U p.1 k.1)) (fun 𝔭 h𝔭 => ?_) _ _ fun k => ?_
      · obtain ⟨k, hk, hmem⟩ := Set.mem_iUnion₂.1 (hF h𝔭)
        exact Opens.mem_iSup.2 ⟨⟨k, hk⟩, hmem⟩
      · exact (hz y p k.1).trans (((Set.mem_iInter₂.1 hy) k.1 k.2).trans (hz x p k.1).symm)
    change (toSpec p.1).symm (z y p) ∈ S
    rw [heq]
    exact hx
  refine ⟨⟨g, hg⟩, fun i => ?_, fun g' hg' => ?_⟩
  · intro x
    refine Subtype.ext (funext fun p => ?_)
    change (toSpec p.1).symm (z x ⟨p.1, p.2.trans (hUW i)⟩) = (f x i).1 p
    rw [RingEquiv.symm_apply_eq]
    refine (hzu x _ _ fun k => ?_).symm
    have hk : rationalOpen P k.1.2.T k.1.2.s ⊆ ((U i ⊓ U k.1.1 : Opens (Spa P)) : Set (Spa P)) :=
      fun y hy => ⟨p.2 (k.2.2 hy), k.2.1 hy⟩
    refine (res_component P (f x i) p ⟨k.1.2, k.2.2.trans p.2⟩ k.2.2).trans ?_
    exact congrArg (toSpec k.1.2)
      (congrArg (fun h => h.1 ⟨k.1.2, hk⟩) (hf x i k.1.1))
  · refine Subtype.ext (RingHom.ext fun x => Subtype.ext (funext fun p => ?_))
    change _ = (toSpec p.1).symm (z x p)
    rw [RingEquiv.eq_symm_apply]
    refine hzu x p _ fun k => ?_
    have hk := congrArg (fun h => h.1 ⟨k.1.2, k.2.1⟩) (hg' k.1.1 x)
    exact (res_component P (g'.1 x) p ⟨k.1.2, k.2.1.trans (hUW k.1.1)⟩ k.2.2).trans
      (congrArg (toSpec k.1.2) hk)

end Gluing

/-- Every Huber pair on a discrete ring is sheafy. -/
theorem isSheafy (P : HuberPair A) : P.IsSheafy := by
  intro c
  refine (isSheaf_iff_isSheaf_of_type _ _).1
    ((TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing_types _).2 ?_)
  intro ι U s hs
  let s' : ∀ i, {f : c →+* structureSections P (U i : Set (Spa P)) // Continuous f} := s
  obtain ⟨g, hg, hu⟩ := existsUnique_glue P (⨆ i, U i) (le_iSup U) le_rfl s' fun x i j =>
    congrArg (fun h : {f : c →+* structureSections P ((U i ⊓ U j : Opens (Spa P)) : Set (Spa P)) //
      Continuous f} => h.1 x) (hs i j)
  refine ⟨g, fun i => Subtype.ext (RingHom.ext fun x => hg i x), fun g' hg' => ?_⟩
  exact hu g' fun i x =>
    congrArg (fun h : {f : c →+* structureSections P (U i : Set (Spa P)) // Continuous f} => h.1 x)
      (hg' i)

end Spa.DiscreteRing
