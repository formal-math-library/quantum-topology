/-
Square-zero thickenings of abelian categories and their flat presentations.
-/
import Canon.Lemmas.Algebra.Homology.DerivedCategory.SquareZero.FourTerm

/-!
# Square-zero thickenings of abelian categories

A square-zero thickening of `B` is a fully faithful exact functor `i` into `B'` with a left inverse
`red`, twists `T` and `T'` and an action `ε : T' ⟶ 𝟭` whose cokernels are the units
`X ⟶ i (red X)`; for modules over a square-zero extension `R'` of `R` by a twist of `R` these are
restriction, reduction and multiplication by the generator.  An object is flat when the kernel of
its action is killed by reduction.  A short exact sequence `0 → K → W → i N → 0` with `W` flat, a
flat presentation of `N`, gives an exact sequence `0 → T N → red K → red W → N → 0`, naturally.

## Main definitions and results

* `CategoryTheory.SquareZeroThickening`, `SquareZeroThickening.IsFlat`
* `SquareZeroThickening.Presentation`, with `left`, `mid`, `right` and `left_naturality`
* `SquareZeroThickening.Presentation.mono_left`, `exact_left_mid`, `exact_mid_right`, `epi_right`
-/

universe v v' u u'

open CategoryTheory Category Limits

noncomputable section

namespace CategoryTheory

variable (B : Type u) [Category.{v} B] [Abelian B] (B' : Type u') [Category.{v'} B'] [Abelian B']

/-- A square-zero thickening of `B`. -/
structure SquareZeroThickening where
  /-- The inclusion of the special fibre. -/
  i : B ⥤ B'
  /-- Reduction. -/
  red : B' ⥤ B
  /-- The twist on the special fibre. -/
  T : B ⥤ B
  /-- The twist. -/
  T' : B' ⥤ B'
  [full : i.Full]
  [faithful : i.Faithful]
  [additive_i : i.Additive]
  [preservesFiniteLimits_i : PreservesFiniteLimits i]
  [preservesFiniteColimits_i : PreservesFiniteColimits i]
  [additive_red : red.Additive]
  [additive_T' : T'.Additive]
  [preservesFiniteLimits_T' : PreservesFiniteLimits T']
  [preservesFiniteColimits_T' : PreservesFiniteColimits T']
  /-- Reduction, as a map. -/
  unit : 𝟭 B' ⟶ red ⋙ i
  /-- Multiplication by the generator. -/
  ε : T' ⟶ 𝟭 B'
  /-- The twists agree on the special fibre. -/
  twistIso : i ⋙ T' ≅ T ⋙ i
  ε_i : ∀ N, ε.app (i.obj N) = 0
  zero : ∀ X, ε.app X ≫ unit.app X = 0
  exact : ∀ X, (ShortComplex.mk (ε.app X) (unit.app X) (zero X)).Exact
  epi_unit : ∀ X, Epi (unit.app X)

namespace SquareZeroThickening

variable {B B'} (𝔗 : SquareZeroThickening B B')

instance : 𝔗.i.Full := 𝔗.full
instance : 𝔗.i.Faithful := 𝔗.faithful
instance : 𝔗.i.Additive := 𝔗.additive_i
instance : PreservesFiniteLimits 𝔗.i := 𝔗.preservesFiniteLimits_i
instance : PreservesFiniteColimits 𝔗.i := 𝔗.preservesFiniteColimits_i
instance : 𝔗.red.Additive := 𝔗.additive_red
instance : 𝔗.T'.Additive := 𝔗.additive_T'
instance : PreservesFiniteLimits 𝔗.T' := 𝔗.preservesFiniteLimits_T'
instance : PreservesFiniteColimits 𝔗.T' := 𝔗.preservesFiniteColimits_T'
instance (X : B') : Epi (𝔗.unit.app X) := 𝔗.epi_unit X

/-- Reduction kills the kernel of the action. -/
def IsFlat (X : B') : Prop :=
  ∀ ⦃A : B'⦄ (z : A ⟶ 𝔗.T'.obj X), z ≫ 𝔗.ε.app X = 0 → z ≫ 𝔗.T'.map (𝔗.unit.app X) = 0

/-- A map to the special fibre factors through reduction. -/
theorem exists_red_desc {X : B'} {N : B} (π : X ⟶ 𝔗.i.obj N) :
    ∃ g : 𝔗.red.obj X ⟶ N, 𝔗.unit.app X ≫ 𝔗.i.map g = π := by
  have h : 𝔗.ε.app X ≫ π = 0 := by
    have := 𝔗.ε.naturality π
    simp only [Functor.id_map] at this
    rw [← this, 𝔗.ε_i, comp_zero]
  refine ⟨𝔗.i.preimage ((𝔗.exact X).desc π h), ?_⟩
  rw [Functor.map_preimage]
  exact (𝔗.exact X).g_desc π h

/-- A flat presentation of an object of the special fibre. -/
structure Presentation (N : B) where
  /-- The kernel. -/
  K : B'
  /-- The flat object. -/
  W : B'
  /-- The inclusion. -/
  ι : K ⟶ W
  /-- The presentation. -/
  π : W ⟶ 𝔗.i.obj N
  zero : ι ≫ π = 0
  shortExact : (ShortComplex.mk ι π zero).ShortExact
  isFlat : 𝔗.IsFlat W

namespace Presentation

variable {𝔗} {N N' : B} (P : 𝔗.Presentation N) (P' : 𝔗.Presentation N')

instance : Mono P.ι := P.shortExact.mono_f

instance : Epi P.π := P.shortExact.epi_g

instance : Epi (ShortComplex.map (ShortComplex.mk P.ι P.π P.zero) 𝔗.T').g :=
  inferInstanceAs (Epi (𝔗.T'.map P.π))

theorem ε_comp_π : 𝔗.ε.app P.W ≫ P.π = 0 := by
  have := 𝔗.ε.naturality P.π
  simp only [Functor.id_map] at this
  rw [← this, 𝔗.ε_i, comp_zero]

/-- The action on the flat object, into the kernel. -/
def actK : 𝔗.T'.obj P.W ⟶ P.K :=
  P.shortExact.exact.lift (𝔗.ε.app P.W) P.ε_comp_π

@[reassoc (attr := simp)]
theorem actK_ι : P.actK ≫ P.ι = 𝔗.ε.app P.W :=
  P.shortExact.exact.lift_f _ _

theorem map_ι_actK : 𝔗.T'.map P.ι ≫ P.actK = 𝔗.ε.app P.K := by
  rw [← cancel_mono P.ι, assoc, actK_ι, 𝔗.ε.naturality]
  rfl

/-- The action of the special fibre into the reduced kernel. -/
def left' : 𝔗.T'.obj (𝔗.i.obj N) ⟶ 𝔗.i.obj (𝔗.red.obj P.K) :=
  (P.shortExact.map_of_exact 𝔗.T').exact.desc (P.actK ≫ 𝔗.unit.app P.K) (by
    show 𝔗.T'.map P.ι ≫ P.actK ≫ 𝔗.unit.app P.K = 0
    rw [reassoc_of% P.map_ι_actK, 𝔗.zero])

@[reassoc (attr := simp)]
theorem map_π_left' : 𝔗.T'.map P.π ≫ P.left' = P.actK ≫ 𝔗.unit.app P.K :=
  (P.shortExact.map_of_exact 𝔗.T').exact.g_desc _ _

/-- The first map of the sequence. -/
def left : 𝔗.T.obj N ⟶ 𝔗.red.obj P.K :=
  𝔗.i.preimage (𝔗.twistIso.inv.app N ≫ P.left')

theorem map_left : 𝔗.i.map P.left = 𝔗.twistIso.inv.app N ≫ P.left' :=
  𝔗.i.map_preimage _

/-- The middle map of the sequence. -/
abbrev mid : 𝔗.red.obj P.K ⟶ 𝔗.red.obj P.W :=
  𝔗.red.map P.ι

/-- The last map of the sequence. -/
def right : 𝔗.red.obj P.W ⟶ N :=
  (𝔗.exists_red_desc P.π).choose

@[reassoc (attr := simp)]
theorem unit_map_right : 𝔗.unit.app P.W ≫ 𝔗.i.map P.right = P.π :=
  (𝔗.exists_red_desc P.π).choose_spec

@[reassoc]
theorem unit_map_mid : 𝔗.unit.app P.K ≫ 𝔗.i.map P.mid = P.ι ≫ 𝔗.unit.app P.W :=
  (𝔗.unit.naturality P.ι).symm

theorem left_mid : P.left ≫ P.mid = 0 := by
  apply 𝔗.i.map_injective
  rw [Functor.map_comp, map_left, assoc, Functor.map_zero, Preadditive.IsIso.comp_left_eq_zero,
    ← cancel_epi (𝔗.T'.map P.π), map_π_left'_assoc, P.unit_map_mid, actK_ι_assoc, 𝔗.zero,
    comp_zero]

theorem mid_right : P.mid ≫ P.right = 0 := by
  apply 𝔗.i.map_injective
  rw [Functor.map_comp, Functor.map_zero, ← cancel_epi (𝔗.unit.app P.K), P.unit_map_mid_assoc,
    P.unit_map_right, P.zero, comp_zero]

/-- The first map is a monomorphism, by flatness. -/
theorem mono_left : Mono P.left := by
  suffices Mono P.left' by
    have : Mono (𝔗.i.map P.left) := by rw [map_left]; infer_instance
    exact 𝔗.i.mono_of_mono_map this
  refine Preadditive.mono_of_cancel_zero _ fun {A} x hx => ?_
  obtain ⟨A', π, _, y, hy⟩ := surjective_up_to_refinements_of_epi (𝔗.T'.map P.π) x
  have hy' : (y ≫ P.actK) ≫ 𝔗.unit.app P.K = 0 := by
    rw [assoc, ← map_π_left', ← reassoc_of% hy, hx, comp_zero]
  obtain ⟨A'', π', _, k, hk⟩ := (𝔗.exact P.K).exact_up_to_refinements (y ≫ P.actK) hy'
  have hz : (π' ≫ y - k ≫ 𝔗.T'.map P.ι) ≫ 𝔗.ε.app P.W = 0 := by
    have h := 𝔗.ε.naturality P.ι
    have hk' : π' ≫ y ≫ P.actK = k ≫ 𝔗.ε.app P.K := hk
    simp only [Functor.id_map] at h
    rw [Preadditive.sub_comp, assoc, assoc, h, ← P.actK_ι, reassoc_of% hk', sub_self]
  have h := congrArg (· ≫ 𝔗.T'.map (𝔗.i.map P.right)) (P.isFlat _ hz)
  simp only [assoc, zero_comp, ← Functor.map_comp, unit_map_right, Preadditive.sub_comp, P.zero,
    Functor.map_zero, comp_zero, sub_zero] at h
  rw [← cancel_epi π, ← cancel_epi π', comp_zero, comp_zero, hy, h]

/-- The sequence is exact at the reduced kernel. -/
theorem exact_left_mid : (ShortComplex.mk P.left P.mid P.left_mid).Exact := by
  rw [← ShortComplex.exact_map_iff_of_faithful _ 𝔗.i, ShortComplex.exact_iff_exact_up_to_refinements]
  intro A (x : A ⟶ 𝔗.i.obj (𝔗.red.obj P.K)) hx
  change x ≫ 𝔗.i.map P.mid = 0 at hx
  obtain ⟨A', π, _, k, hk⟩ := surjective_up_to_refinements_of_epi (𝔗.unit.app P.K) x
  have hk' : (k ≫ P.ι) ≫ 𝔗.unit.app P.W = 0 := by
    rw [assoc, ← P.unit_map_mid, ← reassoc_of% hk, hx, comp_zero]
  obtain ⟨A'', π', _, w, hw⟩ := (𝔗.exact P.W).exact_up_to_refinements (k ≫ P.ι) hk'
  have hkw : π' ≫ k = w ≫ P.actK := by
    rw [← cancel_mono P.ι, assoc, assoc, actK_ι]
    exact hw
  refine ⟨A'', π' ≫ π, epi_comp _ _, w ≫ 𝔗.T'.map P.π ≫ 𝔗.twistIso.hom.app N, ?_⟩
  change (π' ≫ π) ≫ x = (w ≫ 𝔗.T'.map P.π ≫ 𝔗.twistIso.hom.app N) ≫ 𝔗.i.map P.left
  simp [map_left, hk, reassoc_of% hkw]

/-- The sequence is exact at the reduced flat object. -/
theorem exact_mid_right : (ShortComplex.mk P.mid P.right P.mid_right).Exact := by
  rw [← ShortComplex.exact_map_iff_of_faithful _ 𝔗.i, ShortComplex.exact_iff_exact_up_to_refinements]
  intro A (x : A ⟶ 𝔗.i.obj (𝔗.red.obj P.W)) hx
  change x ≫ 𝔗.i.map P.right = 0 at hx
  obtain ⟨A', π, _, w, hw⟩ := surjective_up_to_refinements_of_epi (𝔗.unit.app P.W) x
  have hw' : w ≫ P.π = 0 := by rw [← P.unit_map_right, ← reassoc_of% hw, hx, comp_zero]
  obtain ⟨A'', π', _, k, hk⟩ := P.shortExact.exact.exact_up_to_refinements w hw'
  refine ⟨A'', π' ≫ π, epi_comp _ _, k ≫ 𝔗.unit.app P.K, ?_⟩
  change (π' ≫ π) ≫ x = (k ≫ 𝔗.unit.app P.K) ≫ 𝔗.i.map P.mid
  rw [assoc, assoc, hw, P.unit_map_mid, reassoc_of% hk]

/-- The last map is an epimorphism. -/
theorem epi_right : Epi P.right := by
  have : Epi (𝔗.unit.app P.W ≫ 𝔗.i.map P.right) := by rw [unit_map_right]; infer_instance
  exact 𝔗.i.epi_of_epi_map (epi_of_epi (𝔗.unit.app P.W) _)

/-- The first maps are natural in maps of presentations. -/
theorem left_naturality (n : N ⟶ N') (k : P.K ⟶ P'.K) (w : P.W ⟶ P'.W) (hk : P.ι ≫ w = k ≫ P'.ι)
    (hw : P.π ≫ 𝔗.i.map n = w ≫ P'.π) :
    𝔗.T.map n ≫ P'.left = P.left ≫ 𝔗.red.map k := by
  have hact : P.actK ≫ k = 𝔗.T'.map w ≫ P'.actK := by
    rw [← cancel_mono P'.ι, assoc, assoc, ← hk, actK_ι, actK_ι_assoc]
    exact (𝔗.ε.naturality w).symm
  apply 𝔗.i.map_injective
  have h := 𝔗.twistIso.inv.naturality n
  have hu := 𝔗.unit.naturality k
  simp only [Functor.comp_map, Functor.id_map] at h hu
  rw [Functor.map_comp, Functor.map_comp, map_left, map_left, reassoc_of% h, assoc,
    cancel_epi, ← cancel_epi (𝔗.T'.map P.π), map_π_left'_assoc, ← Functor.map_comp_assoc, hw,
    Functor.map_comp_assoc, map_π_left', ← hu, reassoc_of% hact]

/-- The last maps are natural in maps of presentations. -/
theorem right_naturality (n : N ⟶ N') (w : P.W ⟶ P'.W) (hw : P.π ≫ 𝔗.i.map n = w ≫ P'.π) :
    P.right ≫ n = 𝔗.red.map w ≫ P'.right := by
  apply 𝔗.i.map_injective
  have hu := 𝔗.unit.naturality w
  simp only [Functor.comp_map, Functor.id_map] at hu
  rw [Functor.map_comp, Functor.map_comp, ← cancel_epi (𝔗.unit.app P.W), unit_map_right_assoc, hw,
    ← reassoc_of% hu, unit_map_right]

end Presentation

end SquareZeroThickening

end CategoryTheory

end
