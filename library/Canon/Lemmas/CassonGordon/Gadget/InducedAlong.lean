/-
Induction along a homomorphism of groups: the classes, maps, coverings and orientations.
-/
import Canon.Lemmas.CassonGordon.Model.InducedQuotient
import Canon.Lemmas.CassonGordon.Uniqueness.GluedCopies
import Canon.Lemmas.Covering.Equivariant
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.Orientation.Transport
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# Spaces induced along an injective homomorphism

Along an injective `ι : H →* G` a space with a free action of `H` is an open part of the induced
space, whose translates off the range of `ι` are disjoint from it.  An equivariant map gives a map
of induced spaces, a regular covering with group `H` one with group `G`, along which a lift closes
up by `ι c` when it closed up by `c`, and an orientation kept by `H` one kept by `G`.

## Main definitions and results

* `CassonGordon.isOpenEmbedding_inducedClass`, `CassonGordon.inducedImage`.
* `CassonGordon.inducedMap`, `CassonGordon.inducedBase`.
* `CassonGordon.isQuotientCoveringMap_inducedBase`, `CassonGordon.monodromy_inducedBase`.
* `CassonGordon.exists_orientation_inducedQuotient`.
-/

open Set Function Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace CassonGordon

variable {G H : Type} [CommGroup G] [CommGroup H] {ι : H →* G}
  {Y : Type} [TopologicalSpace Y] [MulAction H Y]

/-- The class of a translate. -/
theorem inducedClass_smul (g : G) (h : H) (y : Y) :
    inducedClass ι g (h • y) = inducedClass ι (g * ι h) y :=
  inducedClass_eq_iff.2 ⟨h, mul_inv_cancel_right _ _, rfl⟩

/-- The first copy is equivariant along the homomorphism. -/
theorem inducedClass_one_smul (h : H) (y : Y) :
    inducedClass ι 1 (h • y) = ι h • inducedClass ι 1 y := by
  rw [inducedClass_smul, smul_inducedClass, one_mul, mul_one]

/-- A class map of an injective homomorphism is injective. -/
theorem injective_inducedClass (hι : Injective ι) (g : G) :
    Injective (inducedClass ι g : Y → InducedQuotient ι Y) := fun y y' e => by
  obtain ⟨h, h1, h2⟩ := inducedClass_eq_iff.1 e
  obtain rfl : h = 1 := hι (by rw [map_one]; exact inv_eq_one.1 (mul_eq_left.1 h1))
  exact h2.symm.trans (one_smul H y')

variable (ι) in
/-- All the translates of a set. -/
def inducedImage (T : Set Y) : Set (InducedQuotient ι Y) := ⋃ g : G, inducedClass ι g '' T

/-- The points of the translates of an invariant set. -/
theorem inducedClass_mem_inducedImage_iff {T : Set Y} (hT : ∀ h : H, ∀ y ∈ T, h • y ∈ T) {g : G}
    {y : Y} : inducedClass ι g y ∈ inducedImage ι T ↔ y ∈ T := by
  refine ⟨fun hy => ?_, fun hy => mem_iUnion.2 ⟨g, y, hy, rfl⟩⟩
  obtain ⟨g', y', hy', e⟩ := mem_iUnion.1 hy
  obtain ⟨h, -, rfl⟩ := inducedClass_eq_iff.1 e.symm
  exact hT h y' hy'

/-- A set is open if it is open in every copy. -/
theorem isOpen_of_preimage_inducedClass {S : Set (InducedQuotient ι Y)}
    (hS : ∀ g, IsOpen (inducedClass ι g ⁻¹' S)) : IsOpen S := by
  refine isQuotientMap_quotient_mk'.isOpen_preimage.1 (isOpen_iff_forall_mem_open.2 fun q hq => ?_)
  refine ⟨Induced.mk ι (Induced.index q) '' (inducedClass ι (Induced.index q) ⁻¹' S), ?_,
    (Induced.isOpenEmbedding_mk _).isOpenMap _ (hS _), Induced.proj q, hq,
    Induced.mk_index_proj q⟩
  rintro _ ⟨y, hy, rfl⟩
  exact hy

/-- The translates of a closed invariant set are closed. -/
theorem isClosed_inducedImage {T : Set Y} (hT : ∀ h : H, ∀ y ∈ T, h • y ∈ T) (hc : IsClosed T) :
    IsClosed (inducedImage ι T) := by
  refine ⟨isOpen_of_preimage_inducedClass fun g => ?_⟩
  convert hc.isOpen_compl using 1
  ext y
  exact not_congr (inducedClass_mem_inducedImage_iff hT)

/-- The translates of a compact set are compact. -/
theorem isCompact_inducedImage [Finite G] {T : Set Y} (hT : IsCompact T) :
    IsCompact (inducedImage ι T) :=
  isCompact_iUnion fun g => hT.image (inducedClass ι g).continuous

/-- **A translate off the range is disjoint from the first copy.** -/
theorem disjoint_smul_range_inducedClass {a : G} (ha : a ∉ ι.range) :
    Disjoint ((a • ·) '' range (inducedClass ι 1 : Y → InducedQuotient ι Y))
      (range (inducedClass ι 1 : Y → InducedQuotient ι Y)) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩ ⟨y', e⟩
  simp only [smul_inducedClass, mul_one] at e
  obtain ⟨h, h1, -⟩ := inducedClass_eq_iff.1 e.symm
  exact ha ⟨h⁻¹, by rw [map_inv, ← h1, one_mul]⟩

section Covering

variable {B : Type} [TopologicalSpace B] (q₀ : C(Y, B)) (hq₀ : ∀ (h : H) y, q₀ (h • y) = q₀ y)

variable (ι) in
/-- The map of the induced space given by an invariant map. -/
def inducedBase : C(InducedQuotient ι Y, B) :=
  ⟨Quotient.lift (fun q => q₀ (Induced.proj q)) (fun q q' e => by
    obtain ⟨h, rfl⟩ : ∃ h : H, h • q' = q := e
    exact hq₀ h _), (q₀.continuous.comp Induced.continuous_proj).quotient_lift _⟩

/-- Its value on a class. -/
theorem inducedBase_class (g : G) (y : Y) :
    inducedBase ι q₀ hq₀ (inducedClass ι g y) = q₀ y := rfl

/-- **Induction of a regular covering.** -/
theorem isQuotientCoveringMap_inducedBase [Finite G] [Finite H] [CompactSpace Y] [T2Space Y]
    [T2Space B] (hq : IsQuotientCoveringMap q₀ H) :
    IsQuotientCoveringMap (inducedBase ι q₀ hq₀) G := by
  have := hq.toContinuousConstSMul
  have := hq.isCancelSMul
  refine IsQuotientCoveringMap.of_free_finite
    ((inducedBase ι q₀ hq₀).continuous.isClosedMap.isQuotientMap
      (inducedBase ι q₀ hq₀).continuous fun b => ?_) (fun {x x'} => ⟨fun e => ?_, ?_⟩)
    fun a x e => eq_one_of_smul_inducedQuotient e
  · obtain ⟨y, rfl⟩ := hq.surjective b
    exact ⟨inducedClass ι 1 y, rfl⟩
  · obtain ⟨g, y, rfl⟩ := exists_inducedClass_eq x
    obtain ⟨g', y', rfl⟩ := exists_inducedClass_eq x'
    obtain ⟨h, rfl⟩ := hq.apply_eq_iff_mem_orbit.1 (e : q₀ y = q₀ y')
    refine ⟨g * ι h * g'⁻¹, ?_⟩
    show (g * ι h * g'⁻¹) • inducedClass ι g' y' = inducedClass ι g (h • y')
    rw [smul_inducedClass, inducedClass_smul, inv_mul_cancel_right]
  · rintro ⟨a, rfl⟩
    obtain ⟨g, y, rfl⟩ := exists_inducedClass_eq x'
    rfl

/-- **The monodromy is carried by the homomorphism.** -/
theorem monodromy_inducedBase [Finite G] [Finite H] [CompactSpace Y] [T2Space Y] [T2Space B]
    (hq : IsQuotientCoveringMap q₀ H) (γ : C(unitInterval, B)) (c : H)
    (hc : ∀ v : C(unitInterval, Y), (∀ r, q₀ (v r) = γ r) → v 1 = c • v 0)
    (u : C(unitInterval, InducedQuotient ι Y)) (hu : ∀ r, inducedBase ι q₀ hq₀ (u r) = γ r) :
    u 1 = ι c • u 0 := by
  have hE := isQuotientCoveringMap_inducedBase (ι := ι) q₀ hq₀ hq
  obtain ⟨y, hy⟩ := hq.surjective (γ 0)
  let v := hq.isCoveringMap.liftPath γ y hy.symm
  have hv : ∀ r, q₀ (v r) = γ r := fun r => congrFun (hq.isCoveringMap.liftPath_lifts γ y _) r
  obtain ⟨a, ha⟩ := hE.apply_eq_iff_mem_orbit.1 ((hu 0).trans (hv 0).symm :
    inducedBase ι q₀ hq₀ (u 0) = inducedBase ι q₀ hq₀ (inducedClass ι 1 (v 0)))
  have hlift : (u : unitInterval → InducedQuotient ι Y) = fun r => a • inducedClass ι 1 (v r) :=
    hE.isCoveringMap.eq_of_comp_eq u.continuous
      ((continuous_const_smul a).comp ((inducedClass ι 1).continuous.comp v.continuous))
      (funext fun r => (hu r).trans ((hv r).symm.trans
        (hE.map_smul a (e := inducedClass ι 1 (v r))).symm)) 0 ha.symm
  rw [congrFun hlift 1, congrFun hlift 0, hc v hv, inducedClass_smul, smul_inducedClass,
    smul_inducedClass, smul_inducedClass, one_mul, mul_one, mul_comm]

end Covering

section Map

variable {K Z : Type} [CommGroup K] [TopologicalSpace Z] [MulAction K Z] {φ : K →* G}
  {χ : K →* H} (hφ : ∀ k, φ k = ι (χ k)) (f : Z → Y) (hf : ∀ k z, f (k • z) = χ k • f z)

/-- The map of induced spaces given by an equivariant map. -/
def inducedMap : InducedQuotient φ Z → InducedQuotient ι Y :=
  Quotient.lift (fun q => inducedClass ι (Induced.index q) (f (Induced.proj q))) (fun q q' e => by
    obtain ⟨k, rfl⟩ : ∃ k : K, k • q' = q := e
    refine inducedClass_eq_iff.2 ⟨χ k, ?_, (hf k _).symm⟩
    exact congrArg (fun a => Induced.index q' * a⁻¹) (hφ k).symm)

/-- Its value on a class. -/
theorem inducedMap_class (g : G) (z : Z) :
    inducedMap hφ f hf (inducedClass φ g z) = inducedClass ι g (f z) := rfl

/-- It is equivariant. -/
theorem inducedMap_smul (a : G) (x : InducedQuotient φ Z) :
    inducedMap hφ f hf (a • x) = a • inducedMap hφ f hf x := by
  obtain ⟨g, z, rfl⟩ := exists_inducedClass_eq x
  rfl

/-- Its image of all translates of a set. -/
theorem image_inducedMap (S : Set Z) :
    inducedMap hφ f hf '' inducedImage φ S = inducedImage ι (f '' S) := by
  simp only [inducedImage, image_iUnion, image_image, inducedMap_class]

/-- It is injective if equal values come from one orbit. -/
theorem injective_inducedMap
    (h : ∀ (c : H) z z', f z = c • f z' → ∃ k, χ k = c ∧ k • z' = z) :
    Injective (inducedMap hφ f hf) := fun x x' e => by
  obtain ⟨g, z, rfl⟩ := exists_inducedClass_eq x
  obtain ⟨g', z', rfl⟩ := exists_inducedClass_eq x'
  obtain ⟨c, hg, hz⟩ := inducedClass_eq_iff.1 e
  obtain ⟨k, rfl, hk⟩ := h c z z' hz.symm
  exact inducedClass_eq_iff.2 ⟨k, (congrArg (fun a => g' * a⁻¹) (hφ k)).trans hg, hk⟩

end Map

variable [Finite H] [ContinuousConstSMul H Y] [IsCancelSMul H Y] [T2Space Y]
  [LocallyCompactSpace Y]

/-- **A class map of an injective homomorphism is openly embedded.** -/
theorem isOpenEmbedding_inducedClass (hι : Injective ι) (g : G) :
    IsOpenEmbedding (inducedClass ι g : Y → InducedQuotient ι Y) :=
  (isLocalHomeomorph_inducedClass g).isOpenEmbedding_of_injective (injective_inducedClass hι g)

/-- A class map is a local diffeomorphism, whatever the model. -/
theorem isLocalDiffeomorph_inducedClass {V M : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] {I : ModelWithCorners ℝ V M} {n : WithTop ℕ∞} [ChartedSpace M Y]
    [IsManifold I n Y] (hsm : ∀ h : H, ContMDiff I I n (h • · : Y → Y)) (g : G) :
    IsLocalDiffeomorph I I n (inducedClass ι g : Y → InducedQuotient ι Y) := fun y => by
  have hY : IsManifold I n (Sheets G Y) := inferInstance
  have hI : IsManifold I n (Induced ι Y) := hY
  have hsI : ∀ h : H, ContMDiff I I n (h • · : Induced ι Y → Induced ι Y) := fun h =>
    Sheets.contMDiff_map _ (hsm h)
  have hq : IsLocalDiffeomorph I I n
      (Quotient.mk (MulAction.orbitRel H (Induced ι Y)) : _ → InducedQuotient ι Y) :=
    MulAction.isLocalDiffeomorph_quotientMk hsI
  exact IsLocalDiffeomorphAt.comp I (InducedQuotient ι Y)
    (IsLocalDiffeomorphAt.of_comp_left (q := (Sheets.proj : Sheets G Y → Y))
      (f := Induced.mk ι g) (Induced.isOpenEmbedding_mk g).continuous.continuousAt
      (Sheets.isLocalDiffeomorph_proj _) ((Diffeomorph.refl I Y n).isLocalDiffeomorph _))
    (hq (Induced.mk ι g y))

/-- The elements of `G` are smooth on the induced space, whatever the model. -/
theorem contMDiff_smul_inducedQuotient_of_model {V M : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [TopologicalSpace M] {I : ModelWithCorners ℝ V M} {n : WithTop ℕ∞}
    [ChartedSpace M Y] [IsManifold I n Y] [IsManifold I n (InducedQuotient ι Y)]
    (hsm : ∀ h : H, ContMDiff I I n (h • · : Y → Y)) (a : G) :
    ContMDiff I I n (a • · : InducedQuotient ι Y → InducedQuotient ι Y) := fun x => by
  obtain ⟨g, y, rfl⟩ := exists_inducedClass_eq x
  exact (isLocalDiffeomorph_inducedClass hsm g y).contMDiffAt_comp_iff.1
    ((isLocalDiffeomorph_inducedClass hsm (a * g)).contMDiff y)

/-- The induced space is a manifold, whatever the model. -/
theorem isManifold_inducedQuotient_of_model {V M : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [TopologicalSpace M] {I : ModelWithCorners ℝ V M} {n : WithTop ℕ∞}
    [ChartedSpace M Y] [IsManifold I n Y]
    (hsm : ∀ h : H, ContMDiff I I n (h • · : Y → Y)) :
    IsManifold I n (InducedQuotient ι Y) := by
  have hY : IsManifold I n (Sheets G Y) := inferInstance
  have hI : IsManifold I n (Induced ι Y) := hY
  have hsI : ∀ h : H, ContMDiff I I n (h • · : Induced ι Y → Induced ι Y) := fun h =>
    Sheets.contMDiff_map _ (hsm h)
  exact MulAction.isManifold_orbitRelQuotient hsI

/-- **An orientation kept by `H` gives one of the induced space kept by `G`.** -/
theorem exists_orientation_inducedQuotient [ChartedSpace (EuclideanSpace ℝ (Fin 4)) Y]
    [IsManifold (𝓡 4) ∞ Y] [IsManifold (𝓡 4) ∞ (InducedQuotient ι Y)]
    (hsm : ∀ h : H, ContMDiff (𝓡 4) (𝓡 4) ∞ (h • · : Y → Y))
    (o : Manifold.Orientation (𝓡 4) Y) (ho : ∀ h : H, o.Preserves o (h • · : Y → Y)) :
    ∃ O : Manifold.Orientation (𝓡 4) (InducedQuotient ι Y),
      (∀ g, o.Preserves O (inducedClass ι g)) ∧
        ∀ a : G, O.Preserves O (a • · : InducedQuotient ι Y → InducedQuotient ι Y) := by
  have hpr := Sheets.isLocalDiffeomorph_proj (ι := G) (N := Y) (I := 𝓡 4) (n := ∞)
  have hpd : ContMDiff (𝓡 4) (𝓡 4) 1 (Induced.proj : Induced ι Y → Y) :=
    hpr.contMDiff.of_le (by simp)
  have hpb : ∀ p, Bijective (mfderiv (𝓡 4) (𝓡 4) (Induced.proj : Induced ι Y → Y) p) :=
    fun p => (hpr p).bijective_mfderiv (by simp)
  let o' : Manifold.Orientation (𝓡 4) (Induced ι Y) := o.comap _ hpd hpb
  have hq := isLocalDiffeomorph_inducedProj (φ := ι) hsm
  obtain ⟨O, hO, -⟩ := o'.existsUnique_preserves_of_isLocalDiffeomorph
    (n := (∞ : ℕ∞ω)) (by simp) hq Quotient.mk_surjective (fun x y e => by
      obtain ⟨h, rfl⟩ : ∃ h : H, h • x = y := Quotient.eq''.1 e.symm
      have hd : ContMDiff (𝓡 4) (𝓡 4) ∞ (h • · : Induced ι Y → Induced ι Y) :=
        contMDiff_smul_induced hsm h
      refine ⟨(h • ·), rfl, Filter.Eventually.of_forall fun z => Quotient.eq''.2 ⟨h, rfl⟩,
        hd.mdifferentiableAt (by simp), ?_⟩
      refine Orientation.PreservesAt.of_comp_left (g := Induced.proj)
        (Orientation.preserves_comap _ _ _ _ _) ?_
        (hpd.mdifferentiableAt one_ne_zero) (hd.mdifferentiableAt (by simp))
      exact ((ho h _).comp (Orientation.preserves_comap _ _ hpd hpb x)
        ((hsm h).mdifferentiableAt (by simp)) (hpd.mdifferentiableAt one_ne_zero)
        ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl))
  have hmk : ∀ g, o.Preserves O (inducedClass ι g) := fun g y => by
    have hd : ContMDiff (𝓡 4) (𝓡 4) ∞ (Induced.mk ι g : Y → Induced ι Y) := Sheets.contMDiff_mk g
    exact Orientation.PreservesAt.comp (g := inducedProj ι) (f := Induced.mk ι g) (o' := o')
      (hO _) (Orientation.PreservesAt.of_comp_left (g := Induced.proj)
        (Orientation.preserves_comap _ _ _ _ _) (Orientation.preservesAt_id _ _)
        (hpd.mdifferentiableAt one_ne_zero) (hd.mdifferentiableAt (by simp)))
      (hq.contMDiff.mdifferentiableAt (by simp)) (hd.mdifferentiableAt (by simp))
  refine ⟨O, hmk, fun a x => ?_⟩
  obtain ⟨g, y, rfl⟩ := exists_inducedClass_eq x
  exact Orientation.PreservesAt.of_comp_right (j := inducedClass ι g) (hmk g y)
    (hmk (a * g) y) ((contMDiff_smul_inducedQuotient hsm a).mdifferentiableAt (by simp))
    ((contMDiff_inducedClass hsm g).mdifferentiableAt (by simp))

end CassonGordon

end
