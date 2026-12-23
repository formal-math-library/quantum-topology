/-
An equivariant filling of a surface with a free action: the root cover of a filling of its
orbit surface.
-/
import Canon.Lemmas.Bordism.Covering.Charts
import Canon.Lemmas.CassonGordon.Filling.Existence
import Canon.Lemmas.CassonGordon.Filling.OrbitSurface
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Manifold.Orientation.Pullback
import Mathlib.RingTheory.RootsOfUnity.Basic

/-!
# Equivariant fillings

Let a finite group `G`, embedded in the circle by `χ`, act freely on a closed oriented surface `F`.
The orbit surface bounds with a map `u` to the circle which has a root `z` upstairs; the
`|G|`-th root cover of that filling is an open oriented 3-manifold with an action of `G`, not
necessarily free, whose end is `ℝ × F`, equivariantly.

## Main definitions and results

* `Knot.CassonGordon.RootSpace`: the root cover of a map to the circle.
* `Knot.CassonGordon.exists_equivariant_filling`.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Knot.CassonGordon

/-- The `N`-th roots of a map to the circle. -/
def RootSpace (N : ℕ) {W : Type} [TopologicalSpace W] (w : W → Circle) : Type :=
  {p : W × Circle // p.2 ^ N = w p.1}

namespace RootSpace

variable {N : ℕ} {W : Type} [TopologicalSpace W] {w : W → Circle}

/-- The topology of the root cover. -/
instance : TopologicalSpace (RootSpace N w) :=
  inferInstanceAs (TopologicalSpace {p : W × Circle // p.2 ^ N = w p.1})

/-- The root cover of a Hausdorff space is Hausdorff. -/
instance [T2Space W] : T2Space (RootSpace N w) :=
  inferInstanceAs (T2Space {p : W × Circle // p.2 ^ N = w p.1})

/-- The projection of the root cover. -/
def proj (p : RootSpace N w) : W := p.1.1

/-- The projection is continuous. -/
theorem continuous_proj : Continuous (proj (N := N) (w := w)) :=
  continuous_fst.comp continuous_subtype_val

/-- The projection is a local homeomorphism. -/
theorem isLocalHomeomorph_proj [NeZero N] (hw : Continuous w) :
    IsLocalHomeomorph (proj (N := N) (w := w)) := by
  classical
  refine IsLocalHomeomorph.mk _ fun p => ?_
  obtain ⟨e, hp, he⟩ := (Circle.isQuotientCoveringMap_npow N).isCoveringMap.isLocalHomeomorph p.1.2
  have he' : ∀ ζ, e ζ = ζ ^ N := fun ζ => (congrFun he ζ).symm
  let inv : W → RootSpace N w := fun h =>
    if hh : w h ∈ e.target then ⟨(h, e.symm (w h)), by rw [← he', e.right_inv hh]⟩ else p
  have hinv : ∀ h, w h ∈ e.target → (inv h).1 = (h, e.symm (w h)) := fun h hh => by
    exact congrArg Subtype.val (dif_pos hh)
  let φ : OpenPartialHomeomorph (RootSpace N w) W :=
    { toFun := proj
      invFun := inv
      source := {q | q.1.2 ∈ e.source}
      target := w ⁻¹' e.target
      map_source' := fun q hq => by
        show w q.1.1 ∈ e.target
        rw [← q.2, ← he']
        exact e.map_source hq
      map_target' := fun h hh => by
        show (inv h).1.2 ∈ e.source
        rw [hinv h hh]
        exact e.map_target hh
      left_inv' := fun q hq => by
        have hq' : w q.1.1 ∈ e.target := by
          rw [← q.2, ← he']
          exact e.map_source hq
        refine Subtype.ext ((hinv _ hq').trans (Prod.ext rfl ?_))
        show e.symm (w q.1.1) = q.1.2
        rw [← q.2, ← he', e.left_inv hq]
      right_inv' := fun h hh => congrArg Prod.fst (hinv h hh)
      open_source := e.open_source.preimage (continuous_snd.comp continuous_subtype_val)
      open_target := e.open_target.preimage hw
      continuousOn_toFun := continuous_proj.continuousOn
      continuousOn_invFun := by
        refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
        refine (continuousOn_id.prodMk (e.continuousOn_symm.comp hw.continuousOn fun h hh => hh)).congr
          fun h hh => hinv h hh }
  exact ⟨φ, hp, fun _ _ => rfl⟩

/-- The preimage of a compact set in the root cover is compact. -/
theorem isCompact_preimage [T2Space W] (hw : Continuous w) {K : Set W} (hK : IsCompact K) :
    IsCompact (proj (N := N) (w := w) ⁻¹' K) := by
  refine IsInducing.subtypeVal.isCompact_iff.2 ((hK.prod isCompact_univ).of_isClosed_subset ?_ ?_)
  · convert (hK.isClosed.preimage continuous_fst).inter
      (isClosed_eq (continuous_snd.pow N) (hw.comp continuous_fst)) using 1
    ext q
    exact ⟨fun ⟨p, hp, hq⟩ => hq ▸ ⟨hp, p.2⟩, fun ⟨h1, h2⟩ => ⟨⟨q, h2⟩, h1, rfl⟩⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨hp, mem_univ _⟩

end RootSpace

/-- A continuous map whose composite with a local diffeomorphism is one, is one. -/
theorem isLocalDiffeomorphAt_of_continuousAt_comp_left {E₁ E₂ E₃ H₁ H₂ H₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [TopologicalSpace H₃]
    {I : ModelWithCorners ℝ E₁ H₁} {J : ModelWithCorners ℝ E₂ H₂} {K : ModelWithCorners ℝ E₃ H₃}
    {A B D : Type*} [TopologicalSpace A] [ChartedSpace H₁ A] [TopologicalSpace B]
    [ChartedSpace H₂ B] [TopologicalSpace D] [ChartedSpace H₃ D] {n : WithTop ℕ∞}
    {f : A → B} {g : B → D} {x : A} (hf : ContinuousAt f x)
    (hg : IsLocalDiffeomorphAt J K n g (f x)) (hgf : IsLocalDiffeomorphAt I K n (g ∘ f) x) :
    IsLocalDiffeomorphAt I J n f x := by
  refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
    (IsLocalDiffeomorphAt.comp J B hgf (g := hg.localInverse) hg.localInverse_isLocalDiffeomorphAt)
    ?_
  filter_upwards [hf.eventually (hg.localInverse_eventuallyEq_left)] with z hz
  exact hz

/-- An injective character of a group of order `N` takes every `N`-th root of unity as a
value. -/
theorem exists_char_eq {G : Type*} [Group G] [Finite G] (χ : G →* Circle) (hχ : Injective χ)
    {ζ : Circle} (h : ζ ^ Nat.card G = 1) : ∃ g, χ g = ζ := by
  classical
  have : Fintype G := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card] at h
  set N := Fintype.card G
  have hpos : 0 < N := Fintype.card_pos
  let S : Finset ℂ := Finset.univ.image fun g : G => (χ g : ℂ)
  have hsub : S ⊆ Polynomial.nthRootsFinset N (1 : ℂ) := fun a ha => by
    obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 ha
    rw [Polynomial.mem_nthRootsFinset hpos, ← Circle.coe_pow, ← map_pow, pow_card_eq_one,
      map_one, Circle.coe_one]
  have hS : S.card = N := Finset.card_image_of_injective _ (Circle.coe_injective.comp hχ)
  have hle : (Polynomial.nthRootsFinset N (1 : ℂ)).card ≤ S.card := by
    rw [hS, Polynomial.nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  have hmem : (ζ : ℂ) ∈ S := by
    rw [Finset.eq_of_subset_of_card_le hsub hle, Polynomial.mem_nthRootsFinset hpos,
      ← Circle.coe_pow, h, Circle.coe_one]
  obtain ⟨g, -, hg⟩ := Finset.mem_image.1 hmem
  exact ⟨g, Circle.coe_injective hg⟩

variable {G : Type} [CommGroup G] [Finite G] {F : Type} [TopologicalSpace F] [T2Space F]
  [CompactSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
  [MulAction G F] [ContinuousConstSMul G F]

/-- **An equivariant filling.** -/
theorem exists_equivariant_filling (χ : G →* Circle) (hχ : Injective χ)
    (hsm : ∀ g : G, ContMDiff (𝓡 2) (𝓡 2) ∞ (g • · : F → F))
    (hfree : ∀ (g : G) (a : F), g • a = a → g = 1) (oF : Manifold.Orientation (𝓡 2) F)
    (hor : ∀ g : G, oF.Preserves oF (g • · : F → F)) :
    ∃ (H : Type) (_ : TopologicalSpace H) (_ : T2Space H)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) H) (_ : IsManifold (𝓡 3) ∞ H)
      (_ : MulAction G H) (_ : ContinuousConstSMul G H)
      (oH : Manifold.Orientation (𝓡 3) H) (col : ℝ × F → H),
      (∀ g : G, ContMDiff (𝓡 3) (𝓡 3) ∞ (g • · : H → H)) ∧
      (∀ g : G, oH.Preserves oH (g • · : H → H)) ∧
      IsOpenEmbedding col ∧ IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ col ∧
      (Manifold.lineOrientation.prod oF).Preserves oH col ∧
      (∀ (g : G) t x, g • col (t, x) = col (t, g • x)) ∧
      (∀ t : ℝ, IsCompact (col '' (Ioi t ×ˢ univ))ᶜ) ∧
      ∀ t : ℝ, IsClosed (col '' (Ici t ×ˢ univ)) := by
  set N := Nat.card G
  have : NeZero N := ⟨Nat.card_pos.ne'⟩
  have hN : ∀ g, χ g ^ N = 1 := fun g => by rw [← map_pow, pow_card_eq_one', map_one]
  obtain ⟨Q, _, _, _, _, _, oQ, π, u, z, hloc, hcov, hoQ, hu, hz, hzN⟩ :=
    exists_orbitSurface_root hsm hfree oF hor χ hN
  obtain ⟨C⟩ := CircleFilling.nonempty oQ hu
  have hw : Continuous C.map := C.contMDiff_map.continuous
  let H := RootSpace N C.map
  let p : H → C.space := RootSpace.proj
  have hp : IsLocalHomeomorph p := RootSpace.isLocalHomeomorph_proj hw
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) H := hp.pullbackChartedSpace
  have : IsManifold (𝓡 3) ∞ H := hp.isManifold_pullbackChartedSpace (𝓡 3) ∞
  have hpd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ p :=
    hp.isLocalDiffeomorph_pullbackChartedSpace (𝓡 3) ∞
  let act : G → H → H := fun g q =>
    ⟨(q.1.1, χ g * q.1.2), by rw [mul_pow, hN, one_mul]; exact q.2⟩
  let _ : MulAction G H :=
    { smul := act
      one_smul := fun q => Subtype.ext (Prod.ext rfl (by
        show χ 1 * q.1.2 = q.1.2
        rw [map_one, one_mul]))
      mul_smul := fun g h q => Subtype.ext (Prod.ext rfl (by
        show χ (g * h) * q.1.2 = χ g * (χ h * q.1.2)
        rw [map_mul, mul_assoc])) }
  have hactc : ∀ g : G, Continuous fun q : H => g • q := fun g =>
    ((continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_const.mul (continuous_snd.comp continuous_subtype_val))).subtype_mk _
  have : ContinuousConstSMul G H := ⟨hactc⟩
  have hp1 : ContMDiff (𝓡 3) (𝓡 3) 1 p := hpd.contMDiff.of_le (by simp)
  have hpbij : ∀ q, Bijective (mfderiv (𝓡 3) (𝓡 3) p q) := fun q =>
    (hpd q).bijective_mfderiv (by simp)
  let oH := C.orientation.comap p hp1 hpbij
  have hop := Manifold.Orientation.preserves_iff_forall_preservesAt.1
    (Manifold.Orientation.preserves_comap C.orientation p hp1 hpbij)
  have hgs : ∀ g : G, ContMDiff (𝓡 3) (𝓡 3) ∞ (g • · : H → H) := fun g =>
    (IsLocalDiffeomorph.contMDiff_comp_iff_left hpd (hactc g)).1
      (hpd.contMDiff : ContMDiff (𝓡 3) (𝓡 3) ∞ (fun q => p (g • q)))
  let col : ℝ × F → H := fun q =>
    ⟨(C.collar (q.1, π q.2), z q.2), by rw [C.map_collar, hzN]⟩
  have hidπ : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      (Prod.map id π : ℝ × F → ℝ × Q) :=
    (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph.prodMap hloc
  have hpc : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ (p ∘ col) := fun q =>
    IsLocalDiffeomorphAt.comp (𝓡 3) _ (hidπ q) (C.isLocalDiffeomorph_collar _)
  have hcolc : Continuous col :=
    ((C.isOpenEmbedding_collar.continuous.comp (continuous_fst.prodMk
      (hcov.continuous.comp continuous_snd))).prodMk
        (z.continuous.comp continuous_snd)).subtype_mk _
  have hcold : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ col := fun q =>
    isLocalDiffeomorphAt_of_continuousAt_comp_left hcolc.continuousAt (hpd _) (hpc q)
  have hcolinj : Injective col := by
    rintro ⟨t, x⟩ ⟨t', x'⟩ h
    have h0 := Subtype.ext_iff.1 h
    have h1 := C.isOpenEmbedding_collar.injective (congrArg Prod.fst h0)
    have ht : t = t' := congrArg Prod.fst h1
    obtain ⟨g, rfl⟩ := hcov.apply_eq_iff_mem_orbit.1 (congrArg Prod.snd h1)
    have h2 : z (g • x') = z x' := congrArg Prod.snd h0
    rw [hz, mul_eq_right] at h2
    refine Prod.ext ht ?_
    show g • x' = x'
    rw [hχ (h2.trans χ.map_one.symm), one_smul]
  have hlift : ∀ (t : ℝ) (x : F) (q : H), p q = C.collar (t, π x) → ∃ g : G, q = col (t, g • x) := by
    intro t x q hq
    have h1 : q.1.2 ^ N = z x ^ N := by
      rw [hzN, ← C.map_collar (t, π x), ← hq]
      exact q.2
    obtain ⟨g, hg⟩ := exists_char_eq χ hχ (ζ := q.1.2 * (z x)⁻¹)
      (show (q.1.2 * (z x)⁻¹) ^ N = 1 by rw [mul_pow, inv_pow, h1, mul_inv_cancel])
    refine ⟨g, Subtype.ext (Prod.ext ?_ ?_)⟩
    · show q.1.1 = C.collar (t, π (g • x))
      rw [hcov.map_smul g]
      exact hq
    · show q.1.2 = z (g • x)
      rw [hz, hg, inv_mul_cancel_right]
  have hpre : ∀ A : Set ℝ, p ⁻¹' (C.collar '' (A ×ˢ univ)) = col '' (A ×ˢ univ) := by
    intro A
    refine Subset.antisymm ?_ ?_
    · rintro q ⟨⟨t, y⟩, ⟨ht, -⟩, hq⟩
      obtain ⟨x, rfl⟩ := hcov.surjective y
      obtain ⟨g, rfl⟩ := hlift t x q hq.symm
      exact ⟨(t, g • x), ⟨ht, mem_univ _⟩, rfl⟩
    · rintro _ ⟨⟨t, x⟩, ⟨ht, -⟩, rfl⟩
      exact ⟨(t, π x), ⟨ht, mem_univ _⟩, rfl⟩
  refine ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, oH, col, hgs, fun g => ?_,
    hcold.isLocalHomeomorph.isOpenEmbedding_of_injective hcolinj, hcold, ?_, fun g t x => ?_,
    fun t => ?_, fun t => ?_⟩
  · refine Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun q => ?_
    refine (hop (g • q)).of_comp_left ?_ ((hp1 _).mdifferentiableAt one_ne_zero)
      (((hgs g) q).mdifferentiableAt (by simp))
    exact hop q
  · refine Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun q => ?_
    refine (hop (col q)).of_comp_left ?_ ((hp1 _).mdifferentiableAt one_ne_zero)
      ((hcold q).mdifferentiableAt (by simp))
    exact Manifold.Orientation.PreservesAt.comp (f := Prod.map id π) (x := q)
      (Manifold.Orientation.preserves_iff_forall_preservesAt.1 C.preserves_collar (q.1, π q.2))
      (Manifold.Orientation.PreservesAt.prodMap (Manifold.Orientation.preservesAt_id _ _)
        (Manifold.Orientation.preserves_iff_forall_preservesAt.1 hoQ q.2) mdifferentiableAt_id
        ((hloc q.2).mdifferentiableAt (by simp)))
      ((C.isLocalDiffeomorph_collar _).mdifferentiableAt (by simp))
      ((hidπ q).mdifferentiableAt (by simp))
  · refine Subtype.ext (Prod.ext ?_ ?_)
    · show C.collar (t, π x) = C.collar (t, π (g • x))
      rw [hcov.map_smul g]
    · exact (hz g x).symm
  · rw [← hpre, ← preimage_compl]
    exact RootSpace.isCompact_preimage hw (C.isCompact_core t)
  · rw [← hpre]
    exact (C.isClosed_collar t).preimage RootSpace.continuous_proj

end Knot.CassonGordon
