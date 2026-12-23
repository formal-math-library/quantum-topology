/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.Pinning
import Canon.ClassicalLanglands.BorelTorus.Sanity
import Canon.Lemmas.ClassicalLanglands.BorelTorusTransport
import Canon.Lemmas.ClassicalLanglands.GLTwoBorelTorus
import Canon.Lemmas.ClassicalLanglands.SemidirectWeights
import Canon.AlgebraicGeometry.Group.Reductive.Pinning.GL2
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.PositiveSystem
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Isomorphism.Pinning
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.SplitStructure.Basic
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.BasedRootDatum
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.DualPinning
import Canon.Lemmas.FurtherTheory.BasedRootDatum.GLTwoTwist
import Canon.Lemmas.FurtherTheory.BasedRootDatum.Reflection
import Canon.Lemmas.RootDatum.RepresentativeAlgebra.Pinning
import Canon.Lemmas.RootDatum.SimpleRootsDetermine

/-!
# Tests for pinnings and their based root data

* A pinning is determined by torus, Borel subgroup and vectors; maps of pinnings compose, match
  simple roots and determine the map of characters.
* The derivative of a root homomorphism is a root vector, which links the pinnings by root
  subgroup isomorphisms to those by root vectors.
* The based root data of a connected reductive group are the root data of its splittings, a notion
  over every commutative ring.
* `GL₂` with the upper triangular matrices, the diagonal torus and the elementary matrix at
  `(0, 1)` is pinned: its only simple root is `(1, -1)`, its based
  root datum is the one of `GL₂`, and it is its own dual.  The lower root, or the base of the
  lower triangular subgroup, fails, and the identity does not map it to the doubled pinning.
* The automorphism `g ↦ w (gᵀ)⁻¹ w⁻¹` of `GL₂` keeps the pinning and moves the torus.
* In a solvable group with the positive roots `1` and `2` only `1` is simple. A solvable group with a
  based root datum has no roots.
* Every pinned connected reductive group has a dual one, unique up to a unique isomorphism; the dual
  of `SL₂` is `PGL₂`.
-/

noncomputable section

open scoped TensorProduct

universe u

namespace HopfAlgebra.PinningSanity

section General

variable {k : Type u} [Field k] [IsAlgClosed k]
  {H : Type u} [CommRing H] [HopfAlgebra k H]
  {H' : Type u} [CommRing H'] [HopfAlgebra k H']
  {H'' : Type u} [CommRing H''] [HopfAlgebra k H'']
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {X' : Type u} [AddCommGroup X'] [Module.Free ℤ X'] [Module.Finite ℤ X']
  {X'' : Type u} [AddCommGroup X''] [Module.Free ℤ X''] [Module.Finite ℤ X'']

/-- A pinning is determined by its torus, its Borel subgroup and its vectors. -/
theorem eq_of_torus_borel_rootVector {P Q : Pinning k H X} (ht : P.torus = Q.torus)
    (hb : P.borel = Q.borel) (hv : P.rootVector = Q.rootVector) : P = Q := by
  obtain ⟨⟨b, t, r, _, _, _, _, hr⟩, v, _, _⟩ := P
  obtain ⟨⟨b', t', r', _, _, _, _, hr'⟩, v', _, _⟩ := Q
  subst hb ht hv
  obtain rfl := hr.unique hr'
  rfl

/-- A pinning is determined by the Borel subgroup, the torus and the vectors of the simple
roots. -/
theorem eq_of_rootVector_simpleRoots : ∀ (k H X : Type u) [Field k] [IsAlgClosed k] [CommRing H]
    [HopfAlgebra k H] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (P Q : Pinning k H X),
    P.toBorelTorus = Q.toBorelTorus →
    (∀ α ∈ P.simpleRoots, P.rootVector α = Q.rootVector α) → P = Q :=
  fun _ _ _ _ _ _ _ _ _ _ P Q hB hv => eq_of_torus_borel_rootVector (congrArg BorelTorus.torus hB)
    (congrArg BorelTorus.borel hB) (funext fun α => by
      by_cases hα : α ∈ P.simpleRoots
      · exact hv α hα
      · rw [not_not.1 (mt (P.rootVector_ne_zero_iff α).1 hα)]
        rw [hB] at hα
        exact (not_not.1 (mt (Q.rootVector_ne_zero_iff α).1 hα)).symm)

/-- The identity maps a pinning only to itself. -/
theorem eq_of_isMappedBy_refl : ∀ (k H X : Type u) [Field k] [IsAlgClosed k] [CommRing H]
    [HopfAlgebra k H] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (P Q : Pinning k H X),
    P.IsMappedBy Q (BialgEquiv.refl k H) (LinearEquiv.refl ℤ X) → P = Q :=
  fun k H X _ _ _ _ _ _ _ P Q h => eq_of_torus_borel_rootVector (BialgHom.ext fun a => by
      have e := h.torus_apply a
      rw [show (LinearEquiv.refl ℤ X).toAddMonoidHom = AddMonoidHom.id X from rfl] at e
      simpa using e)
    (Ideal.ext fun a => h.mem_borel a)
    (funext fun α => PointDerivation.ext fun a => h.rootVector_apply α a)

/-- The identity maps a pinning to itself. -/
theorem isMappedBy_refl (P : Pinning k H X) :
    P.IsMappedBy P (BialgEquiv.refl k H) (LinearEquiv.refl ℤ X) where
  torus_apply a := by
    show P.torus a = _
    rw [show (LinearEquiv.refl ℤ X).toAddMonoidHom = AddMonoidHom.id X from rfl]
    simp
  mem_borel a := Iff.rfl
  rootVector_apply α a := rfl

/-- Maps of pinnings compose. -/
theorem isMappedBy_trans {P : Pinning k H X} {Q : Pinning k H' X'} {R : Pinning k H'' X''}
    {φ : H' ≃ₐc[k] H} {f : X' ≃ₗ[ℤ] X} {ψ : H'' ≃ₐc[k] H'} {g : X'' ≃ₗ[ℤ] X'}
    (h : P.IsMappedBy Q φ f) (h' : Q.IsMappedBy R ψ g) :
    P.IsMappedBy R (ψ.trans φ) (g.trans f) where
  torus_apply a := by
    show P.torus (φ (ψ a)) = _
    rw [h.torus_apply, h'.torus_apply]
    generalize R.torus a = z
    induction z using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single x c => simp
  mem_borel a := (h.mem_borel _).trans (h'.mem_borel a)
  rootVector_apply α a := (h.rootVector_apply (g α) (ψ a)).trans (h'.rootVector_apply α a)

/-- A map of pinnings matches the simple roots. -/
theorem IsMappedBy.apply_mem_simpleRoots_iff {P : Pinning k H X} {Q : Pinning k H' X'}
    {φ : H' ≃ₐc[k] H} {f : X' ≃ₗ[ℤ] X} (h : P.IsMappedBy Q φ f) (α : X') :
    f α ∈ P.simpleRoots ↔ α ∈ Q.simpleRoots := by
  rw [← P.rootVector_ne_zero_iff, ← Q.rootVector_ne_zero_iff, not_iff_not]
  constructor
  · exact fun h0 => PointDerivation.ext fun a => by
      rw [← h.rootVector_apply, h0, map_zero, map_zero]; rfl
  · intro h0
    refine PointDerivation.ext fun a => ?_
    obtain ⟨a, rfl⟩ := EquivLike.surjective φ a
    rw [h.rootVector_apply, h0, map_zero, map_zero]
    rfl

/-- The map of character lattices is determined by the map of groups. -/
theorem IsMappedBy.charMap_unique {P : Pinning k H X} {Q : Pinning k H' X'}
    {φ : H' ≃ₐc[k] H} {f g : X' ≃ₗ[ℤ] X} (hf : P.IsMappedBy Q φ f) (hg : P.IsMappedBy Q φ g) :
    f = g := by
  ext x
  obtain ⟨a, ha⟩ := Q.torus_surjective (AddMonoidAlgebra.single x 1)
  have := (hf.torus_apply a).symm.trans (hg.torus_apply a)
  rw [ha] at this
  simpa [AddMonoidAlgebra.single_left_inj] using this

variable [CharZero k] {ι : Type u} {Y : Type u} [AddCommGroup Y] {R : RootDatum ι X Y} {b : R.Base}

/-- The simple roots of a based root datum of a pinned group are positive roots. -/
theorem HasBasedRootDatum.root_mem_positiveRoots {P : Pinning k H X}
    (h : P.HasBasedRootDatum R b) {i : ι} (hi : i ∈ b.support) :
    R.root i ∈ P.positiveRoots :=
  P.simpleRoots_subset (h.image_support ▸ Set.mem_image_of_mem _ hi)

/-- A solvable group with a based root datum has no roots: with all roots positive, the negative
of a simple root would be simple too. -/
theorem roots_eq_empty_of_borel_eq_bot : ∀ (k H X Y ι : Type u) [Field k] [IsAlgClosed k]
    [CharZero k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X] [Module.Free ℤ X]
    [Module.Finite ℤ X] [AddCommGroup Y] (P : BorelTorus k H X) (R : RootDatum ι X Y) (b : R.Base),
    P.borel = ⊥ → P.HasBasedRootDatum R b → P.roots = ∅ :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ P R b hB h => by
  have hLie : P.borelLie = ⊤ := eq_top_iff.2 fun ξ _ => P.mem_borelLie.2 fun a ha => by
    rw [hB, Ideal.mem_bot] at ha
    rw [ha, map_zero]
  have hpos : P.positiveRoots = Set.range R.root := by
    rw [h.range_root, BorelTorus.positiveRoots, BorelTorus.roots, hLie]
    simp
  have hn : ∀ β ∈ P.positiveRoots, -β ∈ P.positiveRoots := by
    rw [hpos]
    rintro _ ⟨i, rfl⟩
    exact ⟨R.reflectionPerm i i, by simp⟩
  rw [← h.range_root, Set.range_eq_empty_iff]
  refine ⟨fun i => ?_⟩
  obtain ⟨j, hj⟩ : b.support.Nonempty := by
    by_contra hs
    have h0 := b.root_mem_or_neg_mem i
    rw [Finset.not_nonempty_iff_eq_empty.1 hs] at h0
    simp [R.ne_zero i] at h0
  obtain ⟨hj1, hj2⟩ : R.root j ∈ P.simpleRoots := h.image_support ▸ ⟨j, hj, rfl⟩
  have hneg : -R.root j ∈ P.simpleRoots := ⟨hn _ hj1, fun β hβ γ hγ he =>
    hj2 _ (hn β hβ) _ (hn γ hγ) (by rw [← neg_add, he, neg_neg])⟩
  rw [← h.image_support] at hneg
  obtain ⟨m, hm, hmj⟩ := hneg
  rcases eq_or_ne m j with rfl | hne
  · have h2 := congrArg (fun x => R.toLinearMap x (R.coroot m)) hmj
    rw [map_neg, LinearMap.neg_apply, R.root_coroot_two] at h2
    omega
  · have h2 := (LinearIndepOn.pair_iff R.root hne).1 (b.linearIndepOn_root.mono
      (Set.insert_subset hm (Set.singleton_subset_iff.2 hj))) 1 1 (by rw [hmj]; simp)
    exact one_ne_zero h2.1

/-- If the positive roots are those of a base, also with non-simple ones among them, the simple
roots are exactly those of the base. -/
theorem simpleRoots_eq_of_positiveRoots : ∀ (k H X Y ι : Type u) [Field k] [IsAlgClosed k]
    [CommRing H] [HopfAlgebra k H] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    [AddCommGroup Y] [Finite ι] (P : BorelTorus k H X) (R : RootDatum ι X Y) (b : R.Base),
    P.positiveRoots = R.root '' {i | b.IsPos i} → P.simpleRoots = R.root '' b.support :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ P R b h => by
    rw [b.support_eq_indecomposables]
    ext α
    simp only [BorelTorus.simpleRoots, h, RootPairing.indecomposables, Set.mem_ofPred_eq,
      Set.mem_image]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, hdec⟩
      exact ⟨i, ⟨hi, fun j hj m hm e => hdec _ ⟨j, hj, rfl⟩ _ ⟨m, hm, rfl⟩ e.symm⟩, rfl⟩
    · rintro ⟨i, ⟨hi, hdec⟩, rfl⟩
      refine ⟨⟨i, hi, rfl⟩, ?_⟩
      rintro _ ⟨j, hj, rfl⟩ _ ⟨m, hm, rfl⟩ e
      exact hdec j hj m hm e.symm

/-- The coroots of the simple roots of a based root datum are positive coroots. -/
theorem coroot_mem_positiveCoroots : ∀ (k H X Y ι : Type u) [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
    [HopfAlgebra k H] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [AddCommGroup Y]
    (P : BorelTorus k H X) (R : RootDatum ι X Y) (b : R.Base), P.HasBasedRootDatum R b →
    ∀ i ∈ b.support, (R.toLinearMap.flip (R.coroot i)).toAddMonoidHom ∈ P.positiveCoroots :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ P R _ h i hi => ⟨R.root i,
    P.simpleRoots_subset (h.image_support ▸ Set.mem_image_of_mem _ hi), h.isCoroot i⟩

/-- The based root datum of `(G, B, T)` is unique up to the indexing of its roots, for every
affine algebraic group in characteristic zero. -/
theorem hasBasedRootDatum_unique : ∀ (k H X Y Y' ι ι' : Type u) [Field k] [IsAlgClosed k]
    [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [AddCommGroup X]
    [Module.Free ℤ X] [Module.Finite ℤ X] [AddCommGroup Y] [AddCommGroup Y']
    (P : BorelTorus k H X) (R : RootDatum ι X Y) (b : R.Base) (R' : RootDatum ι' X Y')
    (b' : R'.Base), P.HasBasedRootDatum R b → P.HasBasedRootDatum R' b' →
    ∃ e : RootPairing.Equiv R R', (∀ x, e.weightMap x = x) ∧
      ∀ i, e.indexEquiv i ∈ b'.support ↔ i ∈ b.support :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h' =>
    BorelTorus.HasBasedRootDatum.exists_equiv h h'

/-- The torus moves each pinning vector along its line. -/
theorem adjoint_rootVector_mem_line : ∀ (k H X : Type u) [Field k] [IsAlgClosed k] [CommRing H]
    [HopfAlgebra k H] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (P : Pinning k H X)
    (s : Multiplicative X →* k) (α : X),
    PointDerivation.adjoint (P.torusPoint s) (P.rootVector α) ∈
      Submodule.span k {P.rootVector α} :=
  fun _ _ _ _ _ _ _ _ _ _ P s α => by
    rw [P.mem_weightSpace.1 (P.rootVector_mem α) s]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- An automorphism that is the identity on the group is the identity on characters. -/
theorem charMap_eq_refl : ∀ (k H X : Type u) [Field k] [IsAlgClosed k] [CommRing H]
    [HopfAlgebra k H] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (P : Pinning k H X)
    (f : X ≃ₗ[ℤ] X), P.IsMappedBy P (BialgEquiv.refl k H) f → f = LinearEquiv.refl ℤ X :=
  fun _ _ _ _ _ _ _ _ _ _ P _ h => IsMappedBy.charMap_unique h (isMappedBy_refl P)

/-- The roots of a dual pinned group are coroots of the group. -/
theorem IsDual.exists_isCoroot {P : Pinning k H X} {Pd : Pinning k H' (Module.Dual ℤ X)}
    (h : P.IsDual Pd) {l : Module.Dual ℤ X} (hl : l ∈ Pd.roots) :
    ∃ α ∈ P.roots, P.IsCoroot α l.toAddMonoidHom := by
  obtain ⟨ι, _, R, b, heval, hP, hPd⟩ := h
  rw [← hPd.range_root] at hl
  obtain ⟨i, rfl⟩ := hl
  refine ⟨R.root i, hP.range_root ▸ Set.mem_range_self i, ?_⟩
  have e : (R.flip.root i).toAddMonoidHom = (R.toLinearMap.flip (R.coroot i)).toAddMonoidHom := by
    ext x
    exact (heval x _).symm
  rw [e]
  exact hP.isCoroot i

/-- The coroot of a simple root is a simple root of a dual pinned group. -/
theorem IsDual.exists_mem_simpleRoots {P : Pinning k H X}
    {Pd : Pinning k H' (Module.Dual ℤ X)} (h : P.IsDual Pd) {α : X} (hα : α ∈ P.simpleRoots) :
    ∃ l ∈ Pd.simpleRoots, P.IsCoroot α l.toAddMonoidHom := by
  obtain ⟨ι, _, R, b, heval, hP, hPd⟩ := h
  obtain ⟨i, hi, rfl⟩ := hP.image_support.ge hα
  refine ⟨R.coroot i, hPd.image_support ▸ ⟨i, hi, rfl⟩, ?_⟩
  have e : (R.coroot i).toAddMonoidHom =
      (R.toLinearMap.flip (R.coroot i)).toAddMonoidHom := by
    ext x
    exact (heval x _).symm
  rw [e]
  exact hP.isCoroot i

/-- The simple roots of a dual pinned group are the coroots of the simple roots. -/
theorem IsDual.mem_simpleRoots_iff [Algebra.FiniteType k H] {P : Pinning k H X}
    {Pd : Pinning k H' (Module.Dual ℤ X)} (h : P.IsDual Pd) {l : Module.Dual ℤ X} :
    l ∈ Pd.simpleRoots ↔ ∃ α ∈ P.simpleRoots, P.IsCoroot α l.toAddMonoidHom := by
  obtain ⟨ι, _, R, b, heval, hP, hPd⟩ := id h
  have e : ∀ i, (R.coroot i).toAddMonoidHom = (R.toLinearMap.flip (R.coroot i)).toAddMonoidHom :=
    fun i => AddMonoidHom.ext fun x => (heval x _).symm
  constructor
  · intro hl
    obtain ⟨i, hi, rfl⟩ := hPd.image_support.ge hl
    exact ⟨R.root i, hP.image_support ▸ ⟨i, hi, rfl⟩, (e i).symm ▸ hP.isCoroot i⟩
  · rintro ⟨α, hα, hl⟩
    obtain ⟨i, hi, rfl⟩ := hP.image_support.ge hα
    have hli := LinearMap.toAddMonoidHom_injective
      ((e i).trans ((hP.isCoroot i).unique P.toBorelTorus hl))
    exact hli ▸ hPd.image_support ▸ ⟨i, hi, rfl⟩

/-- For connected reductive groups this is the source's notion: every pinned one has a dual pinned
connected reductive group, unique up to a unique isomorphism that is the identity on the
characters of the dual torus. -/
theorem exists_isDual_of_isReductive (hH : IsReductive k H) (hc : ConnectedSpace (PrimeSpectrum H))
    (P : Pinning k H X) :
    ∃ (Hd : Type u) (_ : CommRing Hd) (_ : HopfAlgebra k Hd),
      IsReductive k Hd ∧ ConnectedSpace (PrimeSpectrum Hd) ∧
      ∃ Pd : Pinning k Hd (Module.Dual ℤ X), P.IsDual Pd ∧
        ∀ (Hd' : Type u) [CommRing Hd'] [HopfAlgebra k Hd'] (Pd' : Pinning k Hd' (Module.Dual ℤ X)),
          IsReductive k Hd' → ConnectedSpace (PrimeSpectrum Hd') → P.IsDual Pd' →
            ∃! φ : Hd' ≃ₐc[k] Hd, Pd.IsMappedBy Pd' φ (LinearEquiv.refl ℤ _) := by
  have := hH.1
  have hdec : ∀ {Hd Z : Type u} [CommRing Hd] [HopfAlgebra k Hd] [AddCommGroup Z] [Module.Free ℤ Z]
      [Module.Finite ℤ Z], IsReductive k Hd → ConnectedSpace (PrimeSpectrum Hd) →
      ∀ Q : Pinning k Hd Z, ∃ (ι : Type u) (_ : Finite ι) (R : RootDatum ι Z (Module.Dual ℤ Z)),
        (∀ x l, R.toLinearMap x l = l x) ∧ R.IsReduced ∧
          Nonempty (RootDecomposition Q.torus R) := fun hd _ Q => by
    have := hd.1
    exact hd.exists_rootDecomposition Q.torus_surjective fun ξ hξ =>
      hd.mem_range_torusLieHom_of_forall_lie_eq_zero Q.torus_surjective Q.isMaximalTorus hξ
  obtain ⟨ι, _, R, hev, hred, ⟨F⟩⟩ := hdec hH hc P
  obtain ⟨b, -, hb⟩ := F.exists_hasBasedRootDatum (P := P.toBorelTorus)
  refine P.exists_isDual (fun ι' _ R' _ b' => RootPairing.Base.exists_pinning (P := R') k b') ?_
    R b hev hred hb
  intro Hd Hd' _ _ _ _ hd hc₁ hd' hc₂ ι₁ ι₂ _ _ Pd Pd' R₁ R₂ b₁ b₂ _ _ h₁ h₂ e he
  have := hd.1
  have := hd'.1
  obtain ⟨ι₃, _, R₃, -, _, ⟨F₃⟩⟩ := hdec hd hc₁ Pd
  obtain ⟨ι₄, _, R₄, -, _, ⟨F₄⟩⟩ := hdec hd' hc₂ Pd'
  exact Pinning.existsUnique_isMappedBy hd hd' Pd Pd' h₁ h₂ F₃ F₄ e he

/-- The simple roots of the renamed torus. -/
theorem transport_simpleRoots (P : Pinning k H X) (f : X' ≃ₗ[ℤ] X) :
    (P.toBorelTorus.comapLattice f).simpleRoots = f ⁻¹' P.simpleRoots := by
  ext χ
  simp only [BorelTorus.simpleRoots, BorelTorus.comapLattice_positiveRoots, Set.mem_preimage, Set.mem_ofPred_eq]
  refine and_congr_right fun _ => ⟨fun h β hβ γ hγ he => ?_, fun h β hβ γ hγ he => ?_⟩
  · exact h (f.symm β) (by simpa using hβ) (f.symm γ) (by simpa using hγ)
      (f.injective (by simpa using he))
  · exact h _ hβ _ hγ (by rw [← map_add, he])

/-- A pinning with the characters of its torus renamed along `f`. -/
def transport (P : Pinning k H X) (f : X' ≃ₗ[ℤ] X) : Pinning k H X' where
  toBorelTorus := P.toBorelTorus.comapLattice f
  rootVector χ := P.rootVector (f χ)
  rootVector_mem χ := by rw [BorelTorus.comapLattice_weightSpace]; exact P.rootVector_mem _
  rootVector_ne_zero_iff χ := by rw [transport_simpleRoots]; exact P.rootVector_ne_zero_iff _

/-- The identity of the group maps a pinning to the renamed one, inducing `f`. -/
theorem isMappedBy_transport (P : Pinning k H X) (f : X' ≃ₗ[ℤ] X) :
    P.IsMappedBy (transport P f) (BialgEquiv.refl k H) f where
  torus_apply a := by
    show P.torus a = AddMonoidAlgebra.mapDomainBialgHom k f.toAddMonoidHom
      (AddMonoidAlgebra.mapDomainBialgHom k f.symm.toAddMonoidHom (P.torus a))
    rw [BorelTorus.mapDomain_mapDomain_symm]
  mem_borel a := Iff.rfl
  rootVector_apply α a := rfl

theorem transport_isCoroot (P : Pinning k H X) (f : X' ≃ₗ[ℤ] X) {α : X'} {l : X' →+ ℤ}
    (h : P.IsCoroot (f α) (l.comp f.symm.toAddMonoidHom)) :
    (P.toBorelTorus.comapLattice f).IsCoroot α l := by
  refine ⟨by rw [BorelTorus.comapLattice_roots]; exact h.1, by simpa using h.2.1, ?_⟩
  rw [BorelTorus.comapLattice_weightSpace, BorelTorus.comapLattice_weightSpace, map_neg]
  have e : (P.toBorelTorus.comapLattice f).cocharacterDerivation l =
      P.cocharacterDerivation (l.comp f.symm.toAddMonoidHom) := by
    refine PointDerivation.ext fun a => ?_
    show BorelTorus.cocharacterForm l
        (AddMonoidAlgebra.mapDomainBialgHom k f.symm.toAddMonoidHom (P.torus a)) =
      BorelTorus.cocharacterForm _ (P.torus a)
    induction P.torus a using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single x c => simp [BorelTorus.cocharacterForm_single]
  rw [e]
  exact h.2.2

/-- The coroot of a simple root of a pinned group is a simple root of each dual one. -/
theorem exists_mem_simpleRoots_of_isDual : ∀ (k H H' X : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] [CommRing H'] [HopfAlgebra k H'] [AddCommGroup X]
    [Module.Free ℤ X] [Module.Finite ℤ X] (P : Pinning k H X)
    (Pd : Pinning k H' (Module.Dual ℤ X)), P.IsDual Pd →
    ∀ α ∈ P.simpleRoots, ∃ l ∈ Pd.simpleRoots, P.IsCoroot α l.toAddMonoidHom :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ hα => IsDual.exists_mem_simpleRoots h hα

section RootHom

open Polynomial (aeval)

omit [IsAlgClosed k] in
theorem pointsMap_rootPoint {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (φ : R →ₐ[k] S) (u : H →ₐ[k] Polynomial k) (a : R) :
    pointsMap k H φ (rootPoint u a) = rootPoint u (φ a) :=
  Units.ext (WithConv.ofConv_injective (AlgHom.ext fun f =>
    (Polynomial.aeval_algHom_apply φ a (u f)).symm))

omit [IsAlgClosed k] in
theorem rootPoint_zero (u : H →ₐ[k] Polynomial k)
    (h : rootPoint u (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) k) =
      rootPoint u (MvPolynomial.X 0) * rootPoint u (MvPolynomial.X 1)) :
    rootPoint u (0 : k) = 1 := by
  have := congrArg (pointsMap k H (MvPolynomial.aeval (fun _ : Fin 2 => (0 : k)))) h
  rw [map_mul, pointsMap_rootPoint, pointsMap_rootPoint, pointsMap_rootPoint, map_add,
    MvPolynomial.aeval_X, MvPolynomial.aeval_X, add_zero] at this
  exact left_eq_mul.mp this

omit [IsAlgClosed k] [Module.Free ℤ X] [Module.Finite ℤ X] in
theorem coeff_zero_of_isRootHom {torus : H →ₐ[k] AddMonoidAlgebra k X} {α : X}
    {u : H →ₐ[k] Polynomial k} (hu : IsRootHom torus α u) (f : H) :
    (u f).coeff 0 = Coalgebra.counit (R := k) f := by
  have := congrArg (fun p : Points k H k => p.val.ofConv f) (rootPoint_zero u hu.2.1)
  simpa [rootPoint, Points.ofAlgHom, pointsMap, universalPoint, Polynomial.coeff_zero_eq_aeval_zero]
    using this

omit [IsAlgClosed k] in
theorem comp_leftShift {R : Type u} [CommRing R] [Algebra k R] (φ : H →ₐ[k] R) (g : H →ₐ[k] k) :
    WithConv.toConv (φ.comp (leftShift g)) =
      WithConv.toConv ((Algebra.ofId k R).comp g) * WithConv.toConv φ := by
  refine WithConv.ofConv_injective (AlgHom.ext fun f => ?_)
  rw [AlgHom.convMul_apply]
  simp only [leftShift, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply]
  induction Coalgebra.comul (R := k) f using TensorProduct.induction_on with
  | zero => simp
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul y z => simp [Algebra.smul_def, Algebra.ofId_apply]

omit [IsAlgClosed k] in
theorem comp_rightShift {R : Type u} [CommRing R] [Algebra k R] (φ : H →ₐ[k] R) (g : H →ₐ[k] k) :
    WithConv.toConv (φ.comp (rightShift g)) =
      WithConv.toConv φ * WithConv.toConv ((Algebra.ofId k R).comp g) := by
  refine WithConv.ofConv_injective (AlgHom.ext fun f => ?_)
  rw [AlgHom.convMul_apply]
  simp only [rightShift, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply]
  induction Coalgebra.comul (R := k) f using TensorProduct.induction_on with
  | zero => simp
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul y z => simp [Algebra.smul_def, Algebra.ofId_apply, mul_comm]

/-- The derivative at `0` of a root homomorphism. -/
def rootDerivative {torus : H →ₐ[k] AddMonoidAlgebra k X} {α : X}
    {u : H →ₐ[k] Polynomial k} (hu : IsRootHom torus α u) : PointDerivation k H :=
  PointDerivation.mk ((Polynomial.lcoeff k 1) ∘ₗ u.toLinearMap) fun a b => by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Polynomial.lcoeff_apply, map_mul,
      ← coeff_zero_of_isRootHom hu]
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
    simp

/-- A pinning by isomorphisms onto the simple root subgroups gives one by root vectors: the
derivative of a root homomorphism is a non-zero vector of the root space. -/
theorem rootDerivative_mem (P : BorelTorus k H X) {α : X} {u : H →ₐ[k] Polynomial k}
    (hu : IsRootHom (P.torus : H →ₐ[k] AddMonoidAlgebra k X) α u) :
    rootDerivative hu ∈ P.weightSpace α ∧ rootDerivative hu ≠ 0 := by
  refine ⟨(P.mem_weightSpace).2 fun s => PointDerivation.ext fun f => ?_, fun h0 => ?_⟩
  · let g := P.torusPoint s
    let c : k := s (Multiplicative.ofAdd α)
    let ev : Polynomial (AddMonoidAlgebra k X) →ₐ[k] Polynomial k :=
      Polynomial.mapAlgHom (AddMonoidAlgebra.lift k k X s)
    have h := congrArg (pointsMap k H ev) hu.2.2
    rw [map_mul, map_mul, map_inv, pointsMap_rootPoint, pointsMap_rootPoint] at h
    have e1 : ev (Polynomial.X : Polynomial (AddMonoidAlgebra k X)) = Polynomial.X := by
      simp [ev]
    have e2 : ev (universalTorusPoint k X (Multiplicative.ofAdd α) * Polynomial.X) =
        Polynomial.C c * Polynomial.X := by
      simp [ev, universalTorusPoint, c, AddMonoidAlgebra.lift_single]
    have e3 : pointsMap k H ev (torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k X)
        (universalTorusPoint k X)) =
        pointsMap k H (Algebra.ofId k (Polynomial k)) (Points.ofAlgHom k H g) := by
      refine Units.ext (WithConv.ofConv_injective (AlgHom.ext fun x => ?_))
      show ev (AddMonoidAlgebra.lift k _ X (universalTorusPoint k X) (P.torus x)) =
        (Algebra.ofId k (Polynomial k)) (AddMonoidAlgebra.lift k k X s (P.torus x))
      induction P.torus x using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add y z hy hz => simp only [map_add, hy, hz]
      | single y d => simp [ev, universalTorusPoint, AddMonoidAlgebra.lift_single, Algebra.smul_def]
    rw [e1, e2, e3] at h
    have hinv : (pointsMap k H (Algebra.ofId k (Polynomial k)) (Points.ofAlgHom k H g))⁻¹ =
        pointsMap k H (Algebra.ofId k (Polynomial k)) (Points.ofAlgHom k H (pointInv g)) := by
      rw [← map_inv]
      congr 1
      exact inv_eq_of_mul_eq_one_right
        (Units.ext (mul_inv_cancel (WithConv.toConv g)))
    rw [hinv] at h
    have key : u (pointConjugation g f) = Polynomial.aeval (Polynomial.C c * Polynomial.X) (u f) := by
      have hc : ∀ g' : H →ₐ[k] k, (pointsMap k H (Algebra.ofId k (Polynomial k)) (Points.ofAlgHom k H g')).val =
          WithConv.toConv ((Algebra.ofId k (Polynomial k)).comp g') := fun g' => rfl
      have hu' : (rootPoint u (Polynomial.X : Polynomial k)).val = WithConv.toConv u := by
        refine WithConv.ofConv_injective (AlgHom.ext fun x => ?_)
        exact Polynomial.aeval_X_left_apply (u x)
      have hv := congrArg Units.val h
      rw [Units.val_mul, Units.val_mul, hc, hc, hu', ← comp_leftShift u g, ← comp_rightShift] at hv
      exact congrArg (fun p : WithConv (H →ₐ[k] Polynomial k) => p.ofConv f) hv
    rw [PointDerivation.adjoint_apply]
    show (u (pointConjugation g f)).coeff 1 = _
    rw [key, map_smul, LinearMap.smul_apply]
    show _ = c * (u f).coeff 1
    induction u f using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, Polynomial.coeff_add, hp, hq, mul_add]
    | monomial n a =>
      simp only [Polynomial.aeval_monomial, mul_pow, ← Polynomial.C_pow,
        Polynomial.algebraMap_eq, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow,
        Polynomial.coeff_monomial]
      rcases eq_or_ne n 1 with rfl | hn
      · simp [mul_comm]
      · simp [hn, hn.symm]
  · obtain ⟨f, hf⟩ := hu.1 Polynomial.X
    have := congrArg (fun ξ => PointDerivation.toForm k H ξ f) h0
    simp [rootDerivative, hf] at this

open scoped Classical in
/-- Root homomorphisms at the simple roots give the pinning by their derivatives at `0`. -/
theorem exists_pinning_of_isRootHom (P : BorelTorus k H X) (u : X → (H →ₐ[k] Polynomial k))
    (hu : ∀ α ∈ P.simpleRoots,
      IsRootHom (P.torus : H →ₐ[k] AddMonoidAlgebra k X) α (u α)) :
    ∃ Q : Pinning k H X, Q.toBorelTorus = P ∧
      ∀ α ∈ P.simpleRoots, ∀ a, PointDerivation.toForm k H (Q.rootVector α) a =
        (u α a).coeff 1 := by
  refine ⟨{ toBorelTorus := P
            rootVector := fun α => if h : α ∈ P.simpleRoots then rootDerivative (hu α h) else 0
            rootVector_mem := fun α => ?_
            rootVector_ne_zero_iff := fun α => ?_ }, rfl, fun α hα a => ?_⟩
  · split_ifs with h
    · exact (rootDerivative_mem P (hu α h)).1
    · exact zero_mem _
  · split_ifs with h
    · simp [h, (rootDerivative_mem P (hu α h)).2]
    · simp [h]
  · simp only [dif_pos hα]
    rfl

/-- The based root data of a connected reductive group with a Borel subgroup and a maximal torus
are the root data of its splittings with that torus, based by the simple roots.  Splittings are
defined over every commutative ring. -/
theorem hasBasedRootDatum_iff_exists_splitReductiveGroup [Finite ι] [Module.Finite ℤ Y]
    (hH : IsReductive k H) (hc : ConnectedSpace (PrimeSpectrum H)) (P : BorelTorus k H X) :
    P.HasBasedRootDatum R b ↔
      (∃ S : SplitReductiveGroup k H ι X Y, S.torus = P.torus ∧ S.rootDatum = R) ∧
        R.root '' b.support = P.simpleRoots := by
  have := hH.1
  obtain ⟨ι₀, _, R₀, -, _, ⟨F₀⟩⟩ := hH.exists_rootDecomposition P.torus_surjective fun ξ hξ =>
    hH.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus hξ
  constructor
  · intro h
    obtain ⟨F⟩ := RootDecomposition.exists_ofHasBasedRootDatum F₀ h
    obtain ⟨S, hS, hST⟩ := F.exists_splitReductiveGroup b
    exact ⟨⟨S, hST, hS⟩, h.image_support⟩
  · rintro ⟨⟨S, hST, rfl⟩, hb⟩
    obtain ⟨b₀, -, h₀⟩ := F₀.exists_hasBasedRootDatum (P := P)
    obtain ⟨S₀, hS₀, hST₀⟩ := F₀.exists_splitReductiveGroup b₀
    subst hS₀
    have hcoroot : ∀ i j, S.rootDatum.root i = S₀.rootDatum.root j →
        S.rootDatum.coroot' i = S₀.rootDatum.coroot' j := fun i j hij => by
      obtain ⟨w, hw⟩ := FurtherTheory.exists_point_reflection S i
      obtain ⟨w', hw'⟩ := FurtherTheory.exists_point_reflection S₀ j
      rw [hST] at hw
      rw [hST₀] at hw'
      exact FurtherTheory.coroot_eq_of_reflection P.torus_surjective (S.rootDatum.ne_zero i)
        (S.rootDatum.root_coroot_two i) (hij ▸ S₀.rootDatum.root_coroot_two j)
        (fun x => S.rootDatum.reflection_apply i x)
        (fun x => (S₀.rootDatum.reflection_apply j x).trans (by rw [hij])) hw hw'
    have hmem : ∀ i, S.rootDatum.root i ∈ P.roots := fun i => by
      obtain ⟨u, hu, -⟩ := S.exists_rootHom
      have h := hu i
      rw [hST] at h
      exact ⟨S.rootDatum.ne_zero i, (Submodule.ne_bot_iff _).2 ⟨_, rootDerivative_mem P h⟩⟩
    refine ⟨Set.Subset.antisymm (Set.range_subset_iff.2 hmem) ?_, fun i => ?_, hb⟩
    · rw [← h₀.range_root]
      rintro _ ⟨j, rfl⟩
      obtain ⟨i, hi, -⟩ := b₀.exists_root_eq_of_support (P' := S.rootDatum) (fun j hj => by
        obtain ⟨i, -, hi⟩ := hb.ge (h₀.image_support ▸ Set.mem_image_of_mem _ hj)
        exact ⟨i, hi, hcoroot i j hi⟩) j
      exact ⟨i, hi⟩
    · obtain ⟨j, hj⟩ := h₀.range_root.ge (hmem i)
      have h := h₀.isCoroot j
      rw [hj] at h
      exact (congrArg (fun l => P.IsCoroot _ (LinearMap.toAddMonoidHom l))
        (hcoroot i j hj.symm)).mpr h

end RootHom

end General

section GLTwo

open BorelTorusSanity HopfPoint
open ReductivePinningSanity.GL2 (gl2Datum gl2Base αGL)

variable (K : Type) [Field K] [IsAlgClosed K] [CharZero K]

/-- The only simple root of `GL₂` is `(1, -1)`. -/
theorem simpleRoots_glTwo : (glTwo K).simpleRoots = {(1, -1)} := by
  ext χ
  simp only [BorelTorus.simpleRoots, positiveRoots_glTwo, Set.mem_singleton_iff,
    Set.mem_ofPred_eq, forall_eq]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  subst h
  decide

/-- The pinning of `GL₂` by the upper triangular matrices, the diagonal torus and the elementary
matrix at `(0, 1)`. -/
def pinning : Pinning K (G K) (ℤ × ℤ) where
  toBorelTorus := glTwo K
  rootVector χ := if χ = (1, -1) then unitTangent 0 1 else 0
  rootVector_mem χ := by
    split_ifs with h
    · rw [h]
      simpa [BorelTorusSanity.e] using unitTangent_mem_weightSpace (k := K) 0 1
    · exact zero_mem _
  rootVector_ne_zero_iff χ := by
    rw [simpleRoots_glTwo, Set.mem_singleton_iff]
    split_ifs with h
    · simp [h, unitTangent_ne_zero]
    · simp [h]

theorem pinning_toBorelTorus : (pinning K).toBorelTorus = glTwo K := rfl

/-- The roots `±(1, -1)` and coroots `±(1, -1)` of `GL₂`, with the base `{(1, -1)}`, form the
based root datum of the pinning. -/
theorem hasBasedRootDatum_glTwo :
    (pinning K).HasBasedRootDatum gl2Datum.flip gl2Base.flip where
  range_root := by
    rw [pinning_toBorelTorus, roots_glTwo]
    ext χ
    constructor
    · rintro ⟨b, rfl⟩
      cases b
      · exact Or.inr rfl
      · exact Or.inl rfl
    · rintro (rfl | rfl)
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩
  isCoroot i := by
    rw [pinning_toBorelTorus]
    cases i
    · rw [show (gl2Datum.flip.toLinearMap.flip (gl2Datum.flip.coroot false)).toAddMonoidHom =
        -BorelTorusSanity.coroot by ext; rfl]
      change (glTwo K).IsCoroot ((-1, 1) : ℤ × ℤ) _
      refine ⟨by rw [roots_glTwo]; right; rfl, rfl,
        Submodule.subset_span ⟨unitTangent 1 0, ?_, unitTangent 0 1, ?_, ?_⟩⟩
      · simpa [BorelTorusSanity.e] using unitTangent_mem_weightSpace (k := K) 1 0
      · simpa [BorelTorusSanity.e] using unitTangent_mem_weightSpace (k := K) 0 1
      · refine ext_entry fun i j => ?_
        simp only [entry_lie, entry_unitTangent, entry_cocharacterDerivation, Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;> simp [BorelTorusSanity.coroot, BorelTorusSanity.e]
    · rw [show (gl2Datum.flip.toLinearMap.flip (gl2Datum.flip.coroot true)).toAddMonoidHom =
        BorelTorusSanity.coroot by ext; rfl]
      exact isCoroot_glTwo_iff.2 rfl
  image_support := by
    rw [pinning_toBorelTorus, simpleRoots_glTwo]
    show (fun b => gl2Datum.coroot b) '' ↑({true} : Finset Bool) = _
    rw [Finset.coe_singleton, Set.image_singleton]
    rfl

/-- The base of the lower triangular Borel subgroup is not that of the pinning. -/
theorem not_hasBasedRootDatum_lower (b : gl2Datum.flip.Base) (hb : b.support = {false}) :
    ¬ (pinning K).HasBasedRootDatum gl2Datum.flip b := fun h => by
  have h1 := h.image_support
  rw [pinning_toBorelTorus, simpleRoots_glTwo, hb, Finset.coe_singleton, Set.image_singleton] at h1
  exact absurd (Set.singleton_eq_singleton_iff.1 h1) (by decide)

/-- The vector of the negative root of a pinning of the upper triangular subgroup is zero. -/
theorem rootVector_lower (P : Pinning K (G K) (ℤ × ℤ)) (hP : P.toBorelTorus = glTwo K) :
    P.rootVector (-1, 1) = 0 := by
  by_contra h
  have := (P.rootVector_ne_zero_iff _).1 h
  rw [hP, simpleRoots_glTwo] at this
  exact absurd this (by decide)

/-- The pinning of `GL₂` with twice the root vector. -/
def doubledPinning : Pinning K (G K) (ℤ × ℤ) where
  toBorelTorus := glTwo K
  rootVector χ := (2 : K) • (pinning K).rootVector χ
  rootVector_mem χ := Submodule.smul_mem _ _ ((pinning K).rootVector_mem χ)
  rootVector_ne_zero_iff χ := by
    rw [smul_ne_zero_iff]
    exact ⟨fun h => ((pinning K).rootVector_ne_zero_iff χ).1 h.2,
      fun h => ⟨two_ne_zero, ((pinning K).rootVector_ne_zero_iff χ).2 h⟩⟩

/-- Doubling the root vector gives another pinning, to which the identity does not map. -/
theorem not_isMappedBy_doubled :
    ¬ (pinning K).IsMappedBy (doubledPinning K) (BialgEquiv.refl K _)
      (LinearEquiv.refl ℤ (ℤ × ℤ)) := fun h => by
  have h1 : entry (k := K) 0 1 ((pinning K).rootVector (1, -1)) =
      entry 0 1 ((doubledPinning K).rootVector (1, -1)) :=
    h.rootVector_apply (1, -1) (1 ⊗ₜ GLTwo.x 0 1)
  have h2 : ∀ c : K, ∀ ξ : PointDerivation K (G K), entry 0 1 (c • ξ) = c * entry 0 1 ξ :=
    fun c ξ => by simp [entry]
  simp [doubledPinning, pinning, h2, entry_unitTangent] at h1

/-- A datum with the roots and simple root of `GL₂` whose coroot `(2, 0)` still pairs to `2` with
`(1, -1)`. -/
def wrongCorootDatum : RootDatum Bool (ℤ × ℤ) (Module.Dual ℤ (ℤ × ℤ)) where
  toLinearMap := gl2Datum.flip.toLinearMap
  isPerfPair_toLinearMap := gl2Datum.flip.isPerfPair_toLinearMap
  root := gl2Datum.flip.root
  coroot := ⟨fun b => if b then (2 : ℤ) • LinearMap.fst ℤ ℤ ℤ else (-2 : ℤ) • LinearMap.fst ℤ ℤ ℤ,
    fun a b h => by
      cases a <;> cases b <;>
        first | rfl | (have := LinearMap.congr_fun h (1, 0); simp at this)⟩
  root_coroot_two i := by cases i <;> rfl
  reflectionPerm _ := Equiv.swap true false
  reflectionPerm_root i j := by cases i <;> cases j <;> rfl
  reflectionPerm_coroot i j := by
    cases i <;> cases j <;> ext <;> rfl

/-- The base `{(1, -1)}` of the datum with the wrong coroot. -/
def wrongCorootBase : wrongCorootDatum.Base where
  support := {true}
  linearIndepOn_root := gl2Base.flip.linearIndepOn_root
  linearIndepOn_coroot := by
    simpa using LinearIndepOn.singleton (R := ℤ) (v := wrongCorootDatum.coroot) (i := true)
      (wrongCorootDatum.ne_zero' true)
  root_mem_or_neg_mem := gl2Base.flip.root_mem_or_neg_mem
  coroot_mem_or_neg_mem i := by
    cases i
    · refine Or.inr (AddSubmonoid.subset_closure ⟨true, by simp, ?_⟩)
      ext <;> rfl
    · exact Or.inl (AddSubmonoid.subset_closure ⟨true, by simp, rfl⟩)

/-- The datum with the right roots and base and a wrong coroot is not that of the pinning. -/
theorem not_hasBasedRootDatum_wrongCoroot :
    ¬ (pinning K).HasBasedRootDatum wrongCorootDatum wrongCorootBase := fun h => by
  have h1 := h.isCoroot true
  rw [pinning_toBorelTorus,
    show wrongCorootDatum.root true = ((1, -1) : ℤ × ℤ) from rfl, isCoroot_glTwo_iff] at h1
  have := DFunLike.congr_fun h1 (0, 1)
  exact absurd this (by decide)

/-- In a pinning of `GL₂` the vector of `(1, -1)` has no lower entry. -/
theorem rootVector_entry_lower (P : Pinning K (G K) (ℤ × ℤ)) (hP : P.toBorelTorus = glTwo K) :
    entry 1 0 (P.rootVector (1, -1)) = 0 := by
  by_contra h
  have hm := P.rootVector_mem (1, -1)
  rw [hP] at hm
  exact absurd (mem_weightSpace_iff.1 hm 1 0 h) (by decide)

/-- The map `(a, b) ↦ (-b, -a)` of characters, which fixes the positive root. -/
def negSwap : (ℤ × ℤ) ≃ₗ[ℤ] ℤ × ℤ :=
  (LinearEquiv.prodComm ℤ ℤ ℤ).trans (LinearEquiv.neg ℤ)

/-- The identity of `GL₂` does not induce `(a, b) ↦ (-b, -a)` on the characters of the torus. -/
theorem not_isMappedBy_negSwap :
    ¬ (pinning K).IsMappedBy (pinning K) (BialgEquiv.refl K _) negSwap := fun h => by
  have h1 := DFunLike.congr_fun (IsMappedBy.charMap_unique h (isMappedBy_refl _)) ((1, 0) : ℤ × ℤ)
  exact absurd h1 (by decide)

section Automorphism

open FurtherTheory.GLTwoTwist

omit [CharZero K]

theorem diagTorus_dinv : diagTorus K ((1 : K) ⊗ₜ[K] GLTwo.dinv) =
    AddMonoidAlgebra.single ((-1, -1) : ℤ × ℤ) 1 := by
  have h := congrArg (fun a : GLTwo K => diagTorus K ((1 : K) ⊗ₜ[K] a))
    (GLTwo.det_mul_dinv (k := K))
  simp only [one_tmul_mul, TensorProduct.tmul_sub, map_mul, map_sub, diagTorus_x, diagEntry, e] at h
  have h1 : (AddMonoidAlgebra.single ((1, 1) : ℤ × ℤ) (1 : K)) *
      diagTorus K ((1 : K) ⊗ₜ[K] GLTwo.dinv) = 1 := by
    simpa [AddMonoidAlgebra.single_mul_single, ← Algebra.TensorProduct.one_def] using h
  have h2 : AddMonoidAlgebra.single ((-1, -1) : ℤ × ℤ) (1 : K) *
      AddMonoidAlgebra.single ((1, 1) : ℤ × ℤ) (1 : K) = 1 := by
    simp [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def, ← Prod.zero_eq_mk]
  rw [← one_mul (diagTorus K _), ← h2, mul_assoc, h1, mul_one]

theorem diagTorus_twist (d : Fin 2 → Kˣ) (a : G K) : diagTorus K (twist d a) =
    AddMonoidAlgebra.mapDomainBialgHom K negSwap.toAddMonoidHom (diagTorus K a) := by
  have h : (diagTorus K : G K →ₐ[K] AddMonoidAlgebra K (ℤ × ℤ)).comp
        ((twist d : G K →ₐc[K] G K) : G K →ₐ[K] G K) =
      ((AddMonoidAlgebra.mapDomainBialgHom K negSwap.toAddMonoidHom :
        AddMonoidAlgebra K (ℤ × ℤ) →ₐc[K] AddMonoidAlgebra K (ℤ × ℤ)) :
        AddMonoidAlgebra K (ℤ × ℤ) →ₐ[K] AddMonoidAlgebra K (ℤ × ℤ)).comp
        (diagTorus K : G K →ₐ[K] AddMonoidAlgebra K (ℤ × ℤ)) := GLTwo.baseChange_ext fun i j => by
    change diagTorus K (twist d _) = AddMonoidAlgebra.mapDomainBialgHom K _ (diagTorus K _)
    rw [twist_x, map_smul, map_mul, diagTorus_x, diagTorus_dinv, diagEntry]
    split_ifs with hij
    · subst hij
      rw [div_self', Units.val_one, one_smul, AddMonoidAlgebra.single_mul_single]
      fin_cases i <;> simp [e, negSwap]
    · simp
  exact DFunLike.congr_fun h a

omit [IsAlgClosed K] in
theorem twist_mem_upper (d : Fin 2 → Kˣ) {a : G K} (ha : a ∈ upper K) : twist d a ∈ upper K := by
  have hx : (1 : K) ⊗ₜ[K] (GLTwo.x 1 0 : GLTwo K) ∈ upper K :=
    Ideal.mem_map_of_mem _ (Ideal.subset_span rfl)
  have ha' : a ∈ Ideal.span {(1 : K) ⊗ₜ[K] (GLTwo.x 1 0 : GLTwo K)} := by
    simpa [upper, Ideal.map_span, Set.image_singleton] using ha
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha'
  rw [map_mul, twist_x]
  exact Ideal.mul_mem_left _ _ (Submodule.smul_of_tower_mem _ _ (Ideal.mul_mem_right _ _ hx))

omit [IsAlgClosed K] in
theorem toForm_unitTangent_dinv :
    PointDerivation.toForm K (G K) (unitTangent 0 1) ((1 : K) ⊗ₜ[K] GLTwo.dinv) = 0 := by
  have h := congrArg (fun a : GLTwo K => PointDerivation.toForm K (G K) (unitTangent 0 1)
    ((1 : K) ⊗ₜ[K] a)) (GLTwo.det_mul_dinv (k := K))
  have he : ∀ i j, PointDerivation.toForm K (G K) (unitTangent 0 1) ((1 : K) ⊗ₜ[K] GLTwo.x i j) =
    if 0 = i ∧ 1 = j then 1 else 0 := fun i j => entry_unitTangent i j 0 1
  simp only [one_tmul_mul, TensorProduct.tmul_sub, PointDerivation.toForm_mul, map_sub, he,
    TensorProduct.counit_tmul, GLTwo.counit_x, ← Algebra.TensorProduct.one_def,
    PointDerivation.toForm_one, Bialgebra.counit_mul] at h
  simpa using h

omit [IsAlgClosed K] in
theorem toForm_unitTangent_twist (d : Fin 2 → Kˣ) (a : G K) :
    PointDerivation.toForm K (G K) (unitTangent 0 1) (twist d a) =
      ((d 0 / d 1 : Kˣ) : K) • PointDerivation.toForm K (G K) (unitTangent 0 1) a := by
  have e1 (b : G K) :
    ((twist d : G K →ₐc[K] G K) : G K →ₐ[K] G K).toLinearMap b = twist d b := rfl
  let η : PointDerivation K (G K) := PointDerivation.mk
    (PointDerivation.toForm K (G K) (unitTangent 0 1) ∘ₗ
      ((twist d : G K →ₐc[K] G K) : G K →ₐ[K] G K).toLinearMap) fun a b => by
      simp only [LinearMap.comp_apply, e1, map_mul, PointDerivation.toForm_mul,
        CoalgHomClass.counit_comp_apply]
  have h : η = ((d 0 / d 1 : Kˣ) : K) • unitTangent 0 1 := ext_entry fun i j => by
    rw [entry, PointDerivation.toForm_mk, LinearMap.comp_apply, e1, twist_x, map_smul,
      PointDerivation.toForm_mul, toForm_unitTangent_dinv, mul_zero, zero_add,
      TensorProduct.counit_tmul, counit_dinv, entry, map_smul, LinearMap.smul_apply]
    change _ • (entry i j (unitTangent 0 1) * _) = _ • entry i j (unitTangent 0 1)
    rw [entry_unitTangent]
    split_ifs with h
    · simp [← h.1, ← h.2]
    · simp
  exact (congrArg (fun ξ => PointDerivation.toForm K (G K) ξ a) h).trans (by simp)

variable [CharZero K]

/-- The automorphism `g ↦ (det g)⁻¹ d g d⁻¹` maps the pinning to the one with the vector scaled by
the root and induces `(a, b) ↦ (-b, -a)` on the characters of the torus. -/
theorem isMappedBy_twist (d : Fin 2 → Kˣ) {Q : Pinning K (G K) (ℤ × ℤ)}
    (hQ : Q.toBorelTorus = glTwo K)
    (hv : ∀ χ, Q.rootVector χ = ((d 0 / d 1 : Kˣ) : K) • (pinning K).rootVector χ) :
    (pinning K).IsMappedBy Q (twist d) negSwap where
  torus_apply a := by
    rw [hQ]
    exact diagTorus_twist K d a
  mem_borel a := by
    rw [hQ]
    exact ⟨fun h => twist_inv_twist d a ▸ twist_mem_upper K d⁻¹ h, twist_mem_upper K d⟩
  rootVector_apply χ a := by
    rw [hv, map_smul, LinearMap.smul_apply]
    change PointDerivation.toForm K (G K) (if negSwap χ = (1, -1) then _ else _) _ =
      _ • PointDerivation.toForm K (G K) (if χ = (1, -1) then _ else _) _
    have hχ : negSwap χ = (1, -1) ↔ χ = (1, -1) :=
      negSwap.injective.eq_iff' (b := ((1, -1) : ℤ × ℤ)) rfl
    simp only [hχ]
    split_ifs
    · exact toForm_unitTangent_twist K d a
    · simp

/-- The automorphism `g ↦ w (gᵀ)⁻¹ w⁻¹` of `GL₂`, which is `g ↦ (det g)⁻¹ g`, maps the pinning to
itself and induces `(a, b) ↦ (-b, -a)` on the characters of the torus. -/
theorem isMappedBy_transposeInv :
    (pinning K).IsMappedBy (pinning K) (twist 1) negSwap :=
  isMappedBy_twist K 1 rfl fun χ => by simp

/-- With `d = (2, 1)` the automorphism `g ↦ (det g)⁻¹ d g d⁻¹` maps the pinning to the doubled one,
but not the doubled one to the pinning. -/
theorem isMappedBy_doubled :
    (pinning K).IsMappedBy (doubledPinning K) (twist ![Units.mk0 2 two_ne_zero, 1]) negSwap ∧
      ¬ (doubledPinning K).IsMappedBy (pinning K) (twist ![Units.mk0 2 two_ne_zero, 1])
        negSwap := by
  have h := isMappedBy_twist K ![Units.mk0 2 two_ne_zero, 1] (Q := doubledPinning K) rfl
    fun χ => by simp [doubledPinning]
  refine ⟨h, fun h' => ?_⟩
  have h1 := h'.rootVector_apply (1, -1) ((1 : K) ⊗ₜ[K] GLTwo.x 0 1)
  change PointDerivation.toForm K (G K) ((2 : K) • unitTangent 0 1) _ =
    entry 0 1 (unitTangent 0 1) at h1
  rw [map_smul, LinearMap.smul_apply, toForm_unitTangent_twist] at h1
  change (2 : K) • _ • entry 0 1 (unitTangent 0 1) = entry 0 1 (unitTangent 0 1) at h1
  rw [entry_unitTangent] at h1
  norm_num at h1

end Automorphism

/-- The self-duality `Hom(ℤ × ℤ, ℤ) ≅ ℤ × ℤ`. -/
def selfDual : Module.Dual ℤ (ℤ × ℤ) ≃ₗ[ℤ] ℤ × ℤ where
  toFun l := (l (1, 0), l (0, 1))
  map_add' l m := rfl
  map_smul' c l := rfl
  invFun p := p.1 • LinearMap.fst ℤ ℤ ℤ + p.2 • LinearMap.snd ℤ ℤ ℤ
  left_inv l := by ext <;> simp
  right_inv p := by ext <;> simp

/-- `GL₂` with its standard pinning is its own dual. -/
theorem isDual_glTwo : (pinning K).IsDual (transport (pinning K) selfDual) := by
  have h := hasBasedRootDatum_glTwo K
  have hd : ∀ b, selfDual (gl2Datum.root b) = gl2Datum.coroot b := by
    intro b; cases b <;> rfl
  refine ⟨Bool, inferInstance, gl2Datum.flip, gl2Base.flip, fun x l => rfl, h, ⟨?_, fun i => ?_, ?_⟩⟩
  · show _ = ((pinning K).toBorelTorus.comapLattice selfDual).roots
    rw [BorelTorus.comapLattice_roots, ← h.range_root]
    ext l
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨i, (hd i).symm⟩
    · rintro ⟨i, hi⟩; exact ⟨i, selfDual.injective ((hd i).trans hi)⟩
  · refine transport_isCoroot _ _ ?_
    convert h.isCoroot i using 1
    · exact hd i
    refine AddMonoidHom.ext fun x => ?_
    cases i
    · show x.1 * (-1) + x.2 * 1 = -(x.1 - x.2)
      ring
    · show x.1 * 1 + x.2 * (-1) = x.1 - x.2
      ring
  · show _ = ((pinning K).toBorelTorus.comapLattice selfDual).simpleRoots
    rw [transport_simpleRoots, ← h.image_support]
    ext l
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, (hd i).symm⟩
    · rintro ⟨i, hi, hi'⟩; exact ⟨i, hi, selfDual.injective ((hd i).trans hi')⟩

/-- The identification of `Hom(ℤ × ℤ, ℤ)` with `ℤ × ℤ` that exchanges the two coordinates. -/
def selfDualSwap : Module.Dual ℤ (ℤ × ℤ) ≃ₗ[ℤ] ℤ × ℤ :=
  selfDual.trans (LinearEquiv.prodComm ℤ ℤ ℤ)

/-- With the coordinates exchanged the roots of `GL₂` are still the coroots, but the simple one
is negative, so the renamed pinning is not dual. -/
theorem not_isDual_swap : ¬ (pinning K).IsDual (transport (pinning K) selfDualSwap) := fun h => by
  obtain ⟨l, hl, hc⟩ := IsDual.exists_mem_simpleRoots h (α := ((1, -1) : ℤ × ℤ))
    (by rw [pinning_toBorelTorus, simpleRoots_glTwo]; rfl)
  change l ∈ ((pinning K).toBorelTorus.comapLattice selfDualSwap).simpleRoots at hl
  rw [transport_simpleRoots, pinning_toBorelTorus, simpleRoots_glTwo] at hl
  rw [pinning_toBorelTorus, isCoroot_glTwo_iff] at hc
  have h1 : l (0, 1) = -1 := DFunLike.congr_fun hc (0, 1)
  have h2 : l (0, 1) = 1 := congrArg Prod.fst (Set.mem_singleton_iff.1 hl)
  omega

end GLTwo

section Simple

/-- In `GL₂`, given by its matrix entries, the root `(-1, 1)` is not simple. -/
theorem simpleRoots_glTwoBorelTorus : ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K],
    (GLTwoBorelTorus.glTwo K).simpleRoots = {(1, -1)} :=
  fun _ _ _ _ => Set.ext fun _ => GLTwoBorelTorus.simple_iff

/-- Of the positive roots `1` and `2 = 1 + 1` of `𝔾ₘ ⋉ 𝔾ₐ²` only `1` is simple. -/
theorem simpleRoots_weightTwo : ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K],
    (SemidirectWeights.borelTorus K (w := ![1, 2]) (by decide)).simpleRoots = {1} :=
  fun K _ _ _ => by
  ext α
  simp only [BorelTorus.simpleRoots, SemidirectWeights.positiveRoots_eq, Matrix.range_cons,
    Matrix.range_empty, Set.union_empty, Set.singleton_union, Set.mem_ofPred_eq,
    Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  omega

/-- Of the roots `±1` and `±2` of the solvable group `𝔾ₘ ⋉ 𝔾ₐ⁴`, which are all positive, none is
simple, and the group has no based root datum, although the empty one has the same simple roots. -/
theorem not_hasBasedRootDatum_semidirect : ∀ (K ι Y : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [AddCommGroup Y] (R : RootDatum ι ℤ Y) (b : R.Base),
    ¬ (SemidirectWeights.borelTorus K (w := ![1, -1, 2, -2]) (by decide)).HasBasedRootDatum R b :=
  fun K ι Y _ _ _ _ R b h => by
  have h0 := roots_eq_empty_of_borel_eq_bot K _ ℤ Y ι _ R b rfl h
  have h1 : (1 : ℤ) ∈ (SemidirectWeights.borelTorus K (w := ![1, -1, 2, -2])
      (by decide)).positiveRoots := by
    rw [SemidirectWeights.positiveRoots_eq]
    exact ⟨0, rfl⟩
  exact (h0 ▸ BorelTorus.positiveRoots_subset _ h1 : (1 : ℤ) ∈ (∅ : Set ℤ))

end Simple

section Duality

/-- The dual of `SL₂` is `PGL₂` and conversely: when the characters are numbered by `ℤ`, the simple
root of one is `2` and that of the other is `1`. -/
theorem simpleRoots_of_isDual_slTwo {K H H' : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [CommRing H] [HopfAlgebra K H] [Algebra.FiniteType K H] [CommRing H'] [HopfAlgebra K H']
    {P : Pinning K H ℤ} {Pd : Pinning K H' (Module.Dual ℤ ℤ)} (h : P.IsDual Pd) :
    (P.simpleRoots = {2} → Pd.simpleRoots = {LinearMap.id}) ∧
      (P.simpleRoots = {1} → Pd.simpleRoots = {2 • LinearMap.id}) := by
  have key : ∀ (m n : ℤ), m * n = 2 → P.simpleRoots = {m} →
      Pd.simpleRoots = {n • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)} := fun m n hmn hP => by
    have hl : ∀ l : Module.Dual ℤ ℤ, P.IsCoroot m l.toAddMonoidHom → l = n • LinearMap.id :=
      fun l hl => by
        have h2 : l m = 2 := hl.2.1
        refine LinearMap.ext_ring ?_
        have h3 : l m = m * l 1 := by rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
        have hm : m ≠ 0 := by rintro rfl; omega
        exact (mul_left_cancel₀ hm (h3.symm.trans (h2.trans hmn.symm))).trans (mul_one n).symm
    refine Set.eq_singleton_iff_nonempty_unique_mem.2 ⟨?_, fun l hPd => ?_⟩
    · obtain ⟨l, hl, -⟩ := IsDual.exists_mem_simpleRoots h (α := m) (hP ▸ rfl)
      exact ⟨l, hl⟩
    · obtain ⟨α, hα, hc⟩ := (IsDual.mem_simpleRoots_iff h).1 hPd
      rw [hP] at hα
      obtain rfl := hα
      exact hl l hc
  exact ⟨fun hP => by simpa using key 2 1 (by norm_num) hP,
    fun hP => by simpa using key 1 2 (by norm_num) hP⟩

end Duality

end HopfAlgebra.PinningSanity

end
