import Canon.AlgebraicTopology.StableHomotopy.AndersonDual
import Canon.AlgebraicTopology.StableHomotopy.ConnectiveCover
import Canon.AlgebraicTopology.StableHomotopy.ZeroMorphisms
import Canon.Lemmas.FoundationalLemmas.ConnectiveCover.Composition
import Canon.Lemmas.FoundationalLemmas.EilenbergMacLaneSpectrum.ZModTwo
import Canon.Lemmas.StableHomotopy.IntegerShift
import Canon.Lemmas.StableHomotopy.NegativeStems
import Canon.Lemmas.StableHomotopy.SpherePinch
import Canon.Lemmas.StableHomotopy.StableHopf
import Canon.Lemmas.StableHomotopy.Truncation

/-!
# Tests for the Postnikov covers of spectra

The sphere spectrum has no homotopy below the degree `0` and `π_0 S` is infinite cyclic, so the
identity of the sphere spectrum is a Postnikov cover exactly at the levels `k ≤ 0`, and the
identity of its `m`-fold shift exactly at the levels `k ≤ m`; the inclusion of a truncation of the
sphere spectrum, which replaces its first spaces by points, is a cover at the level `0` whose
source is another spectrum. A map from the point spectrum is a cover at the level `k` exactly when
the target has no homotopy from the degree `k` on: it covers the realised cocycle spectrum `H` of
`ℤ/2`, an Eilenberg–MacLane spectrum, at the level `1` and not at the level `0`, and it does not
cover the sphere spectrum at the levels `0` and `-1`; the map from the sphere spectrum to the point
spectrum is not a cover at the level `0`.  The inclusion of the sphere spectrum as the first factor
of `S × Ω H` is a cover at the level `0` that does kill homotopy: it is no weak equivalence and no
cover at the level `-1`.

A cover at the level `k` is determined up to weak equivalence: a map of covers over `E` is a weak
equivalence, the property is not changed by weak equivalences of the source and of the target, the
homotopy groups of the source are those of `E` from the degree `k` on, the cover is a weak
equivalence exactly when `E` has no homotopy below `k`, and it is also a cover at a lower level `l`
exactly when `E` has no homotopy in the degrees from `l` to `k - 1`.
-/

namespace SequentialSpectrum

universe u

open CategoryTheory
open FoundationalLemmas.EilenbergMacLaneSpectrum (spectrumOf natCard_homotopyGroup_zero)

variable {X X' E E' : SequentialSpectrum.{u}}

/-- The homomorphism of homotopy groups induced by a composite is the composite of the induced
homomorphisms. -/
theorem coe_homotopyGroupMap_comp (g : X' ⟶ X) (f : X ⟶ E) (i : ℤ) :
    ⇑(Hom.homotopyGroupMap (g ≫ f) i) = ⇑(f.homotopyGroupMap i) ∘ ⇑(g.homotopyGroupMap i) :=
  funext fun z => Hom.homotopyGroupMap_comp g f i z

/-- The identity of a spectrum induces bijections of the homotopy groups. -/
theorem bijective_homotopyGroupMap_id (E : SequentialSpectrum.{u}) (i : ℤ) :
    Function.Bijective (Hom.homotopyGroupMap (𝟙 E) i) :=
  ⟨fun a b h => by rwa [Hom.homotopyGroupMap_id, Hom.homotopyGroupMap_id] at h,
    fun b => ⟨b, Hom.homotopyGroupMap_id i b⟩⟩

/-- The identity of a spectrum `E` is a Postnikov cover at the level `k` exactly when `E` has no
homotopy below the degree `k`: a spectrum is its own `k`-connective cover when it is
`k`-connective, and only then. -/
theorem isConnectiveCover_id_iff (E : SequentialSpectrum.{u}) (k : ℤ) :
    IsConnectiveCover k (𝟙 E) ↔ ∀ i : ℤ, i < k → Subsingleton (E.homotopyGroup i) :=
  ⟨fun h => h.subsingleton_homotopyGroup,
    fun h => ⟨h, fun i _ => bijective_homotopyGroupMap_id E i⟩⟩

/-- A Postnikov cover at the level `k` composed with a weak equivalence into its source is a
Postnikov cover at the level `k`, and conversely. -/
theorem isConnectiveCover_weakEquivalences_comp_iff {k : ℤ} (g : X' ⟶ X)
    (hg : weakEquivalences g) (f : X ⟶ E) :
    IsConnectiveCover k (g ≫ f) ↔ IsConnectiveCover k f := by
  have hb : ∀ i : ℤ, Function.Bijective (Hom.homotopyGroupMap (g ≫ f) i) ↔
      Function.Bijective (f.homotopyGroupMap i) := fun i => by
    rw [coe_homotopyGroupMap_comp]
    exact Function.Bijective.of_comp_iff _ (hg i)
  have hs : ∀ i : ℤ, Subsingleton (X'.homotopyGroup i) ↔ Subsingleton (X.homotopyGroup i) :=
    fun i => (Equiv.ofBijective _ (hg i)).subsingleton_congr
  exact ⟨fun h => ⟨fun i hi => (hs i).1 (h.subsingleton_homotopyGroup i hi),
      fun i hi => (hb i).1 (h.bijective_homotopyGroupMap i hi)⟩,
    fun h => ⟨fun i hi => (hs i).2 (h.subsingleton_homotopyGroup i hi),
      fun i hi => (hb i).2 (h.bijective_homotopyGroupMap i hi)⟩⟩

/-- A Postnikov cover of `E` at the level `k` composed with a weak equivalence `E ⟶ E'` is a
Postnikov cover of `E'` at the level `k`, and conversely. -/
theorem isConnectiveCover_comp_weakEquivalences_iff {k : ℤ} (f : X ⟶ E) (h : E ⟶ E')
    (hh : weakEquivalences h) :
    IsConnectiveCover k (f ≫ h) ↔ IsConnectiveCover k f := by
  have hb : ∀ i : ℤ, Function.Bijective (Hom.homotopyGroupMap (f ≫ h) i) ↔
      Function.Bijective (f.homotopyGroupMap i) := fun i => by
    rw [coe_homotopyGroupMap_comp]
    exact Function.Bijective.of_comp_iff' (hh i) _
  exact ⟨fun c => ⟨c.subsingleton_homotopyGroup,
      fun i hi => (hb i).1 (c.bijective_homotopyGroupMap i hi)⟩,
    fun c => ⟨c.subsingleton_homotopyGroup,
      fun i hi => (hb i).2 (c.bijective_homotopyGroupMap i hi)⟩⟩

/-- A weak equivalence into `E` is a Postnikov cover of `E` at the level `k` exactly when `E` has
no homotopy below the degree `k`. -/
theorem isConnectiveCover_iff_of_weakEquivalences {k : ℤ} (f : X ⟶ E)
    (hf : weakEquivalences f) :
    IsConnectiveCover k f ↔ ∀ i : ℤ, i < k → Subsingleton (E.homotopyGroup i) := by
  rw [← isConnectiveCover_id_iff, ← isConnectiveCover_weakEquivalences_comp_iff f hf (𝟙 E),
    Category.comp_id]

/-- Uniqueness of the Postnikov cover: a map between two Postnikov covers of `E` at the level `k`
that commutes with the maps to `E` is a weak equivalence. -/
theorem IsConnectiveCover.weakEquivalences_of_comp_eq {k : ℤ} {f : X ⟶ E} {f' : X' ⟶ E}
    (hf : IsConnectiveCover k f) (hf' : IsConnectiveCover k f') (g : X ⟶ X')
    (hg : g ≫ f' = f) : weakEquivalences g := by
  intro i
  rcases lt_or_ge i k with hi | hi
  · have := hf.subsingleton_homotopyGroup i hi
    have := hf'.subsingleton_homotopyGroup i hi
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun b => ⟨1, Subsingleton.elim _ _⟩⟩
  · have h := hf.bijective_homotopyGroupMap i hi
    rw [← hg, coe_homotopyGroupMap_comp] at h
    exact (Function.Bijective.of_comp_iff' (hf'.bijective_homotopyGroupMap i hi) _).1 h

/-- The homotopy groups of a Postnikov cover of `E` at the level `k` are those of `E` from the
degree `k` on. -/
theorem IsConnectiveCover.nonempty_mulEquiv {k : ℤ} {f : X ⟶ E} (hf : IsConnectiveCover k f)
    (i : ℤ) (hi : k ≤ i) : Nonempty (X.homotopyGroup i ≃* E.homotopyGroup i) :=
  ⟨MulEquiv.ofBijective (f.homotopyGroupMap i) (hf.bijective_homotopyGroupMap i hi)⟩

/-- A Postnikov cover of `E` at the level `k` is a weak equivalence exactly when `E` has no
homotopy below the degree `k`. -/
theorem IsConnectiveCover.weakEquivalences_iff {k : ℤ} {f : X ⟶ E}
    (hf : IsConnectiveCover k f) :
    weakEquivalences f ↔ ∀ i : ℤ, i < k → Subsingleton (E.homotopyGroup i) := by
  constructor
  · intro h i hi
    have := hf.subsingleton_homotopyGroup i hi
    exact (Equiv.ofBijective _ (h i)).symm.subsingleton
  · intro h i
    rcases lt_or_ge i k with hi | hi
    · have := hf.subsingleton_homotopyGroup i hi
      have := h i hi
      exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun b => ⟨1, Subsingleton.elim _ _⟩⟩
    · exact hf.bijective_homotopyGroupMap i hi

/-- The level of a Postnikov cover: a Postnikov cover of `E` at the level `k` is also one at a
lower level `l` exactly when `E` has no homotopy in the degrees `l ≤ i < k`. -/
theorem IsConnectiveCover.isConnectiveCover_iff_of_le {k l : ℤ} {f : X ⟶ E}
    (hf : IsConnectiveCover k f) (hl : l ≤ k) :
    IsConnectiveCover l f ↔ ∀ i : ℤ, l ≤ i → i < k → Subsingleton (E.homotopyGroup i) := by
  constructor
  · intro h i hli hik
    have := hf.subsingleton_homotopyGroup i hik
    exact (Equiv.ofBijective _ (h.bijective_homotopyGroupMap i hli)).symm.subsingleton
  · intro h
    refine ⟨fun i hi => hf.subsingleton_homotopyGroup i (lt_of_lt_of_le hi hl), fun i hi => ?_⟩
    rcases lt_or_ge i k with hik | hik
    · have := hf.subsingleton_homotopyGroup i hik
      have := h i hi hik
      exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun b => ⟨1, Subsingleton.elim _ _⟩⟩
    · exact hf.bijective_homotopyGroupMap i hik

/-- The covers form a tower `p≥k E → p≥l E → E` for `l ≤ k`: a cover at the level `k` of a cover
at the level `l` is a cover at the level `k`. -/
theorem IsConnectiveCover.comp_of_le {k l : ℤ} {f : X ⟶ E'} {g : E' ⟶ E}
    (hf : IsConnectiveCover k f) (hg : IsConnectiveCover l g) (hlk : l ≤ k) :
    IsConnectiveCover k (f ≫ g) :=
  FoundationalLemmas.ConnectiveCover.isConnectiveCover_comp hf hg hlk

/-- A map from the point spectrum to `E` is a Postnikov cover at the level `k` exactly when `E` has
no homotopy from the degree `k` on: then `p≥k E` is a point. -/
theorem isConnectiveCover_point_iff (f : point.{u} ⟶ E) (k : ℤ) :
    IsConnectiveCover k f ↔ ∀ i : ℤ, k ≤ i → Subsingleton (E.homotopyGroup i) := by
  constructor
  · intro h i hi
    exact (Equiv.ofBijective _ (h.bijective_homotopyGroupMap i hi)).symm.subsingleton
  · intro h
    refine ⟨fun i _ => inferInstance, fun i hi => ?_⟩
    have := h i hi
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun b => ⟨1, Subsingleton.elim _ _⟩⟩

/-- The example of the entry, `p≥1 HA = * → HA`: the map from the point spectrum to an
Eilenberg–MacLane spectrum `H` of an abelian group `A`, whose only homotopy group is
`π_0 H ≅ A`, is a Postnikov cover at the level `1`. -/
theorem IsEilenbergMacLane.isConnectiveCover_one_point {H : SequentialSpectrum.{u}} {A : Type*}
    [AddCommGroup A] {θ : H.homotopyGroup 0 →* Multiplicative A} (hH : H.IsEilenbergMacLane θ)
    (f : point.{u} ⟶ H) : IsConnectiveCover 1 f :=
  (isConnectiveCover_point_iff f 1).2 fun i hi => hH.2 i (by omega)

/-- The point spectrum does not cover an Eilenberg–MacLane spectrum `H` of a nontrivial abelian
group `A` at the level `0`: the group `π_0 H ≅ A` has to be kept. -/
theorem IsEilenbergMacLane.not_isConnectiveCover_zero_point {H : SequentialSpectrum.{u}}
    {A : Type*} [AddCommGroup A] [Nontrivial A] {θ : H.homotopyGroup 0 →* Multiplicative A}
    (hH : H.IsEilenbergMacLane θ) (f : point.{u} ⟶ H) : ¬ IsConnectiveCover 0 f := fun h => by
  have := (isConnectiveCover_point_iff f 0).1 h 0 le_rfl
  have : Subsingleton (Multiplicative A) := (Equiv.ofBijective _ hH.1).symm.subsingleton
  exact not_subsingleton (Multiplicative A) this

/-- An Eilenberg–MacLane spectrum `H` of an abelian group in degree `0` is its own Postnikov
cover at the level `0`. -/
theorem IsEilenbergMacLane.isConnectiveCover_zero_id {H : SequentialSpectrum.{u}} {A : Type*}
    [AddCommGroup A] {θ : H.homotopyGroup 0 →* Multiplicative A} (hH : H.IsEilenbergMacLane θ) :
    IsConnectiveCover 0 (𝟙 H) :=
  (isConnectiveCover_id_iff H 0).2 fun i hi => hH.2 i (by omega)

/-- The group `π_0` of the sphere spectrum is not trivial: it is infinite cyclic. -/
theorem not_subsingleton_homotopyGroup_sphereSpectrum_zero :
    ¬ Subsingleton (sphereSpectrum.{u}.homotopyGroup 0) := fun _ =>
  not_subsingleton (Multiplicative ℤ) sphereHomotopyGroupZeroEquiv.{u}.toEquiv.subsingleton

/-- The sphere spectrum is its own Postnikov cover at the level `0`: it has no homotopy in
negative degrees. -/
theorem isConnectiveCover_zero_id_sphereSpectrum : IsConnectiveCover 0 (𝟙 sphereSpectrum.{u}) :=
  (isConnectiveCover_id_iff _ 0).2 subsingleton_homotopyGroup_sphereSpectrum_of_neg

/-- The sphere spectrum is also its own Postnikov cover at the level `-1`. -/
theorem isConnectiveCover_neg_one_id_sphereSpectrum :
    IsConnectiveCover (-1) (𝟙 sphereSpectrum.{u}) :=
  (isConnectiveCover_id_iff _ (-1)).2 fun i hi =>
    subsingleton_homotopyGroup_sphereSpectrum_of_neg i (by omega)

/-- The sphere spectrum is not its own Postnikov cover at the level `1`: the cover at the level
`1` has to kill `π_0 S ≅ ℤ`. -/
theorem not_isConnectiveCover_one_id_sphereSpectrum :
    ¬ IsConnectiveCover 1 (𝟙 sphereSpectrum.{u}) := fun h =>
  not_subsingleton_homotopyGroup_sphereSpectrum_zero (h.subsingleton_homotopyGroup 0 one_pos)

/-- The identity of the sphere spectrum is a Postnikov cover exactly at the levels `k ≤ 0`. -/
theorem isConnectiveCover_id_sphereSpectrum_iff (k : ℤ) :
    IsConnectiveCover k (𝟙 sphereSpectrum.{u}) ↔ k ≤ 0 := by
  rw [isConnectiveCover_id_iff]
  constructor
  · intro h
    by_contra hk
    exact not_subsingleton_homotopyGroup_sphereSpectrum_zero (h 0 (by omega))
  · intro hk i hi
    exact subsingleton_homotopyGroup_sphereSpectrum_of_neg i (by omega)

/-- A Postnikov cover at the level `0` whose source is not the target: the truncation of the
sphere spectrum below the level `m`, whose first `m` spaces are points, with its inclusion into
the sphere spectrum. -/
theorem isConnectiveCover_zero_truncationι_sphereSpectrum (m : ℕ) :
    IsConnectiveCover 0 (sphereSpectrum.{u}.truncationι m) :=
  (isConnectiveCover_iff_of_weakEquivalences _ (weakEquivalences_truncationι _ m)).2
    subsingleton_homotopyGroup_sphereSpectrum_of_neg

/-- The point spectrum does not cover the sphere spectrum at the level `0`: the map does not reach
`π_0 S ≅ ℤ`. -/
theorem not_isConnectiveCover_zero_point_sphereSpectrum :
    ¬ IsConnectiveCover 0 (0 : point.{u} ⟶ sphereSpectrum.{u}) := fun h =>
  not_subsingleton_homotopyGroup_sphereSpectrum_zero
    ((isConnectiveCover_point_iff _ 0).1 h 0 le_rfl)

/-- The point spectrum does not cover the sphere spectrum at the level `-1` either: the groups
are to be compared in all degrees `i ≥ -1`, among them `0`. -/
theorem not_isConnectiveCover_neg_one_point_sphereSpectrum :
    ¬ IsConnectiveCover (-1) (0 : point.{u} ⟶ sphereSpectrum.{u}) := fun h =>
  not_subsingleton_homotopyGroup_sphereSpectrum_zero
    ((isConnectiveCover_point_iff _ (-1)).1 h 0 (by omega))

/-- The map from the sphere spectrum to the point spectrum is not a Postnikov cover at the level
`0`: it is onto on all homotopy groups, and it is not injective on `π_0`. -/
theorem not_isConnectiveCover_zero_toPoint_sphereSpectrum :
    ¬ IsConnectiveCover 0 (toPoint sphereSpectrum.{u}) := fun h =>
  not_subsingleton_homotopyGroup_sphereSpectrum_zero
    (Equiv.ofBijective _ (h.bijective_homotopyGroupMap 0 le_rfl)).subsingleton

/-- The `m`-fold shift of the sphere spectrum, the `m`-fold suspension for `m ≥ 0` and the
`-m`-fold loop spectrum for `m < 0`, is its own Postnikov cover exactly at the levels `k ≤ m`:
its lowest homotopy group is `π_m ≅ π_0 S`. -/
theorem isConnectiveCover_id_shift_sphereSpectrum_iff (m k : ℤ) :
    IsConnectiveCover k
        (𝟙 (suspension^[m.toNat] (loop^[(-m).toNat] sphereSpectrum.{u}))) ↔ k ≤ m := by
  have e : ∀ j : ℤ, Subsingleton
      ((suspension^[m.toNat] (loop^[(-m).toNat] sphereSpectrum.{u})).homotopyGroup (j + m)) ↔
        Subsingleton (sphereSpectrum.{u}.homotopyGroup j) := fun j => by
    obtain ⟨c⟩ := nonempty_mulEquiv_homotopyGroup_shift sphereSpectrum.{u} m j
    exact c.toEquiv.subsingleton_congr
  rw [isConnectiveCover_id_iff]
  constructor
  · intro h
    by_contra hk
    have h0 := h (0 + m) (by omega)
    exact not_subsingleton_homotopyGroup_sphereSpectrum_zero ((e 0).1 h0)
  · intro hk i hi
    obtain ⟨j, rfl⟩ : ∃ j : ℤ, i = j + m := ⟨i - m, by omega⟩
    exact (e j).2 (subsingleton_homotopyGroup_sphereSpectrum_of_neg j (by omega))

/-- If `X` has no homotopy below the degree `k`, the inclusion `(id, 0)` of `X` as the first
factor of `X × F` is a Postnikov cover at the level `k` exactly when `F` has no homotopy from the
degree `k` on: the cover of `X × F` forgets exactly the homotopy of `F`. -/
theorem isConnectiveCover_prodLift_id_zero_iff {F : SequentialSpectrum.{u}} {k : ℤ}
    (hX : ∀ i : ℤ, i < k → Subsingleton (X.homotopyGroup i)) :
    IsConnectiveCover k (prodLift (𝟙 X) (0 : X ⟶ F)) ↔
      ∀ i : ℤ, k ≤ i → Subsingleton (F.homotopyGroup i) := by
  have hfst : ∀ (i : ℤ) (a : X.homotopyGroup i), (prodFst X F).homotopyGroupMap i
      (Hom.homotopyGroupMap (prodLift (𝟙 X) (0 : X ⟶ F)) i a) = a := fun i a => by
    rw [← Hom.homotopyGroupMap_comp, prodLift_fst, Hom.homotopyGroupMap_id]
  constructor
  · refine fun h i hi => ⟨fun z w => ?_⟩
    have h1 : ∀ z : F.homotopyGroup i, z = 1 := fun z => by
      obtain ⟨a, ha⟩ := (h.bijective_homotopyGroupMap i hi).2
        (Hom.homotopyGroupMap (prodLift (0 : F ⟶ X) (𝟙 F)) i z)
      have e := congrArg ((prodSnd X F).homotopyGroupMap i) ha
      rw [← Hom.homotopyGroupMap_comp, ← Hom.homotopyGroupMap_comp, prodLift_snd, prodLift_snd,
        homotopyGroupMap_zero_apply, Hom.homotopyGroupMap_id] at e
      exact e.symm
    rw [h1 z, h1 w]
  · refine fun h => ⟨hX, fun i hi => ⟨fun a b hab => ?_, fun z => ?_⟩⟩
    · rw [← hfst i a, hab, hfst]
    · have := h i hi
      exact ⟨(prodFst X F).homotopyGroupMap i z,
        homotopyGroupMap_prod_injective i (hfst i _) (Subsingleton.elim _ _)⟩

/-- The group `π_0` of the cocycle spectrum of `ℤ/2` has two elements, so it is not trivial. -/
theorem not_subsingleton_homotopyGroup_spectrumOf_zero :
    ¬ Subsingleton ((spectrumOf (ZMod 2)).homotopyGroup 0) := fun _ =>
  absurd (natCard_homotopyGroup_zero (ZMod 2)) (by simp)

/-- The example of the entry for `A = ℤ/2`, `p≥1 H = * → H`: the map from the point spectrum to
the Eilenberg–MacLane spectrum `H` of `ℤ/2` is a Postnikov cover at the level `1`. -/
theorem isConnectiveCover_one_point_spectrumOf :
    IsConnectiveCover 1 (0 : point.{0} ⟶ spectrumOf (ZMod 2)) :=
  (isConnectiveCover_point_iff _ 1).2 fun i hi =>
    FoundationalLemmas.EilenbergMacLaneSpectrum.subsingleton_homotopyGroup (ZMod 2) (by omega)

/-- The point spectrum does not cover the Eilenberg–MacLane spectrum of `ℤ/2` at the level `0`:
the group `π_0` of the degree of the level has to be kept. -/
theorem not_isConnectiveCover_zero_point_spectrumOf :
    ¬ IsConnectiveCover 0 (0 : point.{0} ⟶ spectrumOf (ZMod 2)) := fun h =>
  not_subsingleton_homotopyGroup_spectrumOf_zero
    ((isConnectiveCover_point_iff _ 0).1 h 0 le_rfl)

/-- A cover that does kill homotopy: for the Eilenberg–MacLane spectrum `H` of `ℤ/2`, the
inclusion of the sphere spectrum as the first factor of `S × Ω H` is a Postnikov cover at the level
`0`. It is no weak equivalence and no cover at the level `-1`, since `π_{-1} (Ω H) ≅ ℤ/2` is not
trivial. -/
theorem isConnectiveCover_zero_prodLift_spectrumOf :
    let f := prodLift (𝟙 sphereSpectrum.{0})
      (0 : sphereSpectrum.{0} ⟶ (spectrumOf (ZMod 2)).loop)
    IsConnectiveCover 0 f ∧ ¬ weakEquivalences f ∧ ¬ IsConnectiveCover (-1) f := by
  intro f
  have e : ∀ i : ℤ, Subsingleton ((spectrumOf (ZMod 2)).loop.homotopyGroup i) ↔
      Subsingleton ((spectrumOf (ZMod 2)).homotopyGroup (i + 1)) := fun i => by
    obtain ⟨d⟩ := nonempty_mulEquiv_homotopyGroup_shift (spectrumOf (ZMod 2)) (-1) (i + 1)
    obtain ⟨c⟩ := nonempty_mulEquiv_homotopyGroup_of_eq (spectrumOf (ZMod 2)).loop
      (show i = i + 1 + -1 by omega)
    exact (c.trans d).toEquiv.subsingleton_congr
  have hlow : ¬ IsConnectiveCover (-1) f := fun hc =>
    not_subsingleton_homotopyGroup_spectrumOf_zero ((e (-1)).1
      ((isConnectiveCover_prodLift_id_zero_iff fun i hi =>
        subsingleton_homotopyGroup_sphereSpectrum_of_neg i (by omega)).1 hc (-1) le_rfl))
  refine ⟨(isConnectiveCover_prodLift_id_zero_iff
    subsingleton_homotopyGroup_sphereSpectrum_of_neg).2 fun i hi => (e i).2
      (FoundationalLemmas.EilenbergMacLaneSpectrum.subsingleton_homotopyGroup (ZMod 2) (by omega)),
    fun hw => hlow ?_, hlow⟩
  exact ⟨fun i hi => subsingleton_homotopyGroup_sphereSpectrum_of_neg i (by omega),
    fun i _ => hw i⟩

/-- The cover kills every degree below its level, not the degree next to it alone: the loop
spectrum `Ω H` of the Eilenberg–MacLane spectrum of `ℤ/2` has no homotopy in the degree `0`, and it
is not its own cover at the level `1`, since `π_{-1} (Ω H) ≅ ℤ/2`. -/
theorem not_isConnectiveCover_one_id_loop_spectrumOf :
    ¬ IsConnectiveCover 1 (𝟙 (spectrumOf (ZMod 2)).loop) := fun h => by
  obtain ⟨d⟩ := nonempty_mulEquiv_homotopyGroup_shift (spectrumOf (ZMod 2)) (-1) 0
  obtain ⟨c⟩ := nonempty_mulEquiv_homotopyGroup_of_eq (spectrumOf (ZMod 2)).loop
    (show (-1 : ℤ) = 0 + -1 by omega)
  have := h.subsingleton_homotopyGroup (-1) (by omega)
  exact not_subsingleton_homotopyGroup_spectrumOf_zero (c.trans d).symm.toEquiv.subsingleton

/-- The zero endomorphism of the sphere spectrum is no cover at the level `0`: an abstract
isomorphism of the groups is not enough, the map has to induce one. -/
theorem not_isConnectiveCover_zero_zero_sphereSpectrum :
    ¬ IsConnectiveCover 0 (0 : sphereSpectrum.{u} ⟶ sphereSpectrum.{u}) := fun h =>
  not_subsingleton_homotopyGroup_sphereSpectrum_zero ⟨fun a b =>
    (h.bijective_homotopyGroupMap 0 le_rfl).1 (by
      rw [homotopyGroupMap_zero_apply, homotopyGroupMap_zero_apply])⟩

/-- The map from the Eilenberg–MacLane spectrum of `ℤ/2` to the point spectrum is no cover at the
level `0`: it is onto, and not injective in the degree of the level. -/
theorem not_isConnectiveCover_zero_toPoint_spectrumOf :
    ¬ IsConnectiveCover 0 (toPoint (spectrumOf (ZMod 2))) := fun h =>
  not_subsingleton_homotopyGroup_spectrumOf_zero
    (Equiv.ofBijective _ (h.bijective_homotopyGroupMap 0 le_rfl)).subsingleton

/-- The Eilenberg–MacLane spectrum of `ℤ/2` has a Postnikov cover at every level: itself at the
levels `k ≤ 0` and the point spectrum at the levels `k > 0`. -/
theorem exists_isConnectiveCover_spectrumOf (k : ℤ) :
    ∃ (X : SequentialSpectrum.{0}) (f : X ⟶ spectrumOf (ZMod 2)), IsConnectiveCover k f := by
  rcases le_or_gt k 0 with hk | hk
  · exact ⟨_, 𝟙 _, (isConnectiveCover_id_iff _ k).2 fun i hi =>
      FoundationalLemmas.EilenbergMacLaneSpectrum.subsingleton_homotopyGroup (ZMod 2) (by omega)⟩
  · exact ⟨_, 0, (isConnectiveCover_point_iff _ k).2 fun i hi =>
      FoundationalLemmas.EilenbergMacLaneSpectrum.subsingleton_homotopyGroup (ZMod 2) (by omega)⟩

/-- The example of the entry exists: some Eilenberg–MacLane spectrum of `ℤ/2` in degree `0` is
covered at the level `1` by the point spectrum, and not at the level `0`. -/
theorem exists_isEilenbergMacLane_isConnectiveCover_one_point :
    ∃ (H : SequentialSpectrum.{0}) (θ : H.homotopyGroup 0 →* Multiplicative (ZMod 2)),
      H.IsEilenbergMacLane θ ∧ IsConnectiveCover 1 (0 : point.{0} ⟶ H) ∧
        ¬ IsConnectiveCover 0 (0 : point.{0} ⟶ H) := by
  obtain ⟨H, θ, hH⟩ :=
    FoundationalLemmas.EilenbergMacLaneSpectrum.exists_isEilenbergMacLane_zmod_two
  exact ⟨H, θ, hH, hH.isConnectiveCover_one_point _, hH.not_isConnectiveCover_zero_point _⟩

end SequentialSpectrum
