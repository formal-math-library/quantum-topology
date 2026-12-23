/-
The orientation of a manifold with parametrised boundary is fixed by the parametrisation.
-/
import Canon.FiniteTypeFoundations.Cobordism.Basic
import Canon.Lemmas.FiniteTypeFoundations.LocalDegree.Carries
import Canon.Lemmas.AlgebraicTopology.RelChainClassMap
import Canon.Lemmas.TopManifold.BoundaryCollar
import Canon.Lemmas.TopManifold.OrientationCriterion

/-!
# Orientations and parametrised boundaries

A cobordism asks that on one patch of the top face some half-open box carry the standard
orientation to that of the manifold.  Two such boxes differ near the patch by a homeomorphism of
the half-space which is the identity on the plane; extended by the identity above it is a local
homeomorphism of three-space, of degree one.  So the choice of box does not matter, the
parametrisation fixes the orientation of a connected manifold, and on an orientable one it
preserves one of the two orientations.

## Main definitions and results

* `FiniteTypeFoundations.spaceClass`: the local classes of the orientation of three-space.
* `FiniteTypeFoundations.IsPatch m ψ`: a box under the patch extending the parametrisation `m`.
* `FiniteTypeFoundations.preservesBoundaryOrientation_iff`: preservation read at the points.
* `FiniteTypeFoundations.preservesOn_of_param`: a homeomorphism carrying parametrisation to
  parametrisation preserves the orientations.
* `FiniteTypeFoundations.exists_preservesBoundaryOrientation`: existence of the orientation.
* `FiniteTypeFoundations.Cobordism.equivalent_of_homeomorph`: equivalence of cobordisms.
-/

open AlgebraicTopology Set Topology TopManifold Module
open scoped unitInterval

noncomputable section

namespace FiniteTypeFoundations

open LocalDegree

/-- A point of a set which is a neighbourhood of it has a small simplex around it whose frame has
a given orientation. -/
theorem exists_simplex_around {U : Set Space} {q : Space} (hU : U ∈ 𝓝 q) :
    ∃ (a : Fin 4 → Space) (_ : ∀ t : stdSimplex ℝ (Fin 4), SingularSimplex.affine a t ∈ U)
      (t₀ : stdSimplex ℝ (Fin 4)) (w : Basis (Fin 3) ℝ Space), (∀ k, 0 < t₀ k) ∧
      SingularSimplex.affine a t₀ = q ∧ (∀ i, w i = a i.succ - a 0) ∧
      w.orientation = spaceOrientation := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
  let t₀ : stdSimplex ℝ (Fin 4) := ⟨fun _ => 1 / 4, fun _ => by norm_num, by norm_num⟩
  obtain ⟨w, hw, hsub⟩ := exists_basis_simplexAround_subset_ball (F := Space)
    finrank_euclideanSpace_fin (by norm_num) q spaceOrientation hr t₀
  exact ⟨simplexAround q w t₀, fun t => hball (hsub t), t₀, w,
    fun _ => by show (0 : ℝ) < 1 / 4; norm_num,
    sum_smul_simplexAround _ w (stdSimplex.sum_eq_one t₀),
    fun i => (simplexAround_succ_sub _ w t₀ i).symm, hw⟩

/-- Near a point where the domain is a neighbourhood any simplex computes the class. -/
theorem hasSimplexClass_iff_relChainClass {X : Type} [TopologicalSpace X] {D : Set Space}
    {g : Space → X} (hg : ContinuousOn g D) (hinj : InjOn g D) {q : Space} (hD : D ∈ 𝓝 q)
    {a : Fin 4 → Space} (ha : ∀ t : stdSimplex ℝ (Fin 4), SingularSimplex.affine a t ∈ D)
    {t₀ : stdSimplex ℝ (Fin 4)} (ht₀ : ∀ k, 0 < t₀ k) (h₀ : SingularSimplex.affine a t₀ = q)
    {w : Basis (Fin 3) ℝ Space} (hw : ∀ i, w i = a i.succ - a 0)
    (hω : w.orientation = spaceOrientation) (κ : homologyAlong ℤ ({g q} : Set X) 3) :
    HasSimplexClass hg (g q) spaceOrientation κ ↔
      relChainClass ({g q}ᶜ : Set X) 3 (Finsupp.single (affineSimplexOn hg a ha) 1) = κ := by
  refine ⟨?_, fun h => ⟨a, ha, t₀, w, ht₀, congrArg g h₀, hw, hω, h⟩⟩
  rintro ⟨a', ha', t₀', w', ht₀', h₀', hw', hω', hκ⟩
  have hp : SingularSimplex.affine a' t₀' = q := hinj (ha' t₀') (mem_of_mem_nhds hD) h₀'
  have key := (homologousRel_affineSimplexOn hg hD
    (fun p hp hpx => hinj hp (mem_of_mem_nhds hD) hpx) a' a ha' ha t₀' t₀ ht₀' ht₀ hp h₀
    w' w hw' hw).1 (hω'.trans hω.symm)
  rw [← hκ]
  refine (relChainClass_eq_of_homologousRel ?_ key).symm
  refine singularChainBoundary_single_affineSimplexOn_mem_compl hinj a' ha' w' hw' 1 ?_
  rw [singleton_subset_iff]
  exact ⟨_, affine_mem_openSimplex a' ht₀', h₀'⟩

/-- The standard orientation has a class at every point of three-space. -/
theorem exists_spaceClass (q : Space) :
    ∃ κ : homologyAlong ℤ ({q} : Set Space) 3, Submodule.span ℤ {κ} = ⊤ ∧
      HasSimplexClass (continuousOn_id (s := (univ : Set Space))) q spaceOrientation κ :=
  exists_hasSimplexClass (g := id) (hg := continuousOn_id) finrank_euclideanSpace_fin (by norm_num)
    isOpen_univ (injOn_id _) (fun U _ hU => by rwa [image_id]) (mem_univ q) spaceOrientation

/-- The local classes of the standard orientation of three-space. -/
def spaceClass : ClassFamily 3 Space := fun q => (exists_spaceClass q).choose

/-- The class of the standard orientation is that of its simplices. -/
theorem hasSimplexClass_spaceClass (q : Space) :
    HasSimplexClass (continuousOn_id (s := (univ : Set Space))) q spaceOrientation (spaceClass q) :=
  (exists_spaceClass q).choose_spec.2

/-- The classes of the standard orientation are a family of generators. -/
theorem isFamilyOn_spaceClass : IsFamilyOn spaceClass univ := by
  have hloc : IsLocallyConsistent ℤ 3 spaceClass := by
    intro q
    obtain ⟨U, hU, hqU, ζ, hζ⟩ := (hasSimplexClass_spaceClass q).exists_nhds (injOn_id _)
      fun V _ hV => by rwa [image_id]
    exact ⟨U, hU, hqU, ζ, fun y hy =>
      (hζ y hy).unique (hasSimplexClass_spaceClass y) isOpen_univ (injOn_id _)⟩
  have hi : IsOpenEmbedding (Subtype.val : ↥(univ : Set Space) → Space) :=
    isOpen_univ.isOpenEmbedding_subtypeVal
  obtain ⟨ω, hω⟩ := homologyAlong.exists_map_eq (R := ℤ) _ hi spaceClass
  refine ⟨isOpen_univ, fun x _ => ⟨Homeomorph.ulift.symm.toOpenPartialHomeomorph, by simp⟩, ω,
    hloc.of_map_eq _ hi hω, fun p => ?_, hω⟩
  refine (span_singleton_apply_eq_top_iff _ (homologyAlong.bijective_map ℤ _ hi p 3) _).1 ?_
  rw [hω]
  exact (exists_spaceClass (p : Space)).choose_spec.1

/-- A map of a set has the simplex class of a family exactly when it carries the standard classes
to it. -/
theorem hasSimplexClass_iff_carries {X : Type} [TopologicalSpace X] {D U : Set Space}
    {g : Space → X} (hg : ContinuousOn g D) (hinj : InjOn g D) (hU : IsOpen U) (hUD : U ⊆ D)
    {q : Space} (hq : q ∈ U) (ν : ClassFamily 3 X) :
    HasSimplexClass hg (g q) spaceOrientation (ν (g q)) ↔ Carries spaceClass ν g q := by
  obtain ⟨a, ha, t₀, w, ht₀, h₀, hw, hω⟩ := exists_simplex_around (hU.mem_nhds hq)
  have haD : ∀ t : stdSimplex ℝ (Fin 4), SingularSimplex.affine a t ∈ D := fun t => hUD (ha t)
  rw [hasSimplexClass_iff_relChainClass hg hinj (Filter.mem_of_superset (hU.mem_nhds hq) hUD)
    haD ht₀ h₀ hw hω]
  -- the simplex in the open set
  let s : C(stdSimplex ℝ (Fin 4), U) :=
    ⟨fun t => ⟨SingularSimplex.affine a t, ha t⟩,
      (SingularSimplex.affine a).continuous.subtype_mk _⟩
  let p : U := ⟨q, hq⟩
  let z : singularChain U 3 := Finsupp.single (SingularSimplex.ofMap s) 1
  let v : C(U, Space) := ⟨Subtype.val, continuous_subtype_val⟩
  let r : C(U, X) := ⟨U.domRestrict g, (hg.mono hUD).domRestrict⟩
  have hri : Function.Injective r := (hinj.mono hUD).injective
  have hz : singularChainBoundary U 3 z ∈ singularChainsIn U ({p}ᶜ : Set U) (3 - 1) := by
    have : Nonempty U := ⟨p⟩
    classical
    let g₀ : Space → U := fun x => if hx : x ∈ U then ⟨x, hx⟩ else p
    have hg₀ : ContinuousOn g₀ U := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : U.domRestrict g₀ = id := funext fun x => dif_pos x.2
      rw [this]
      exact continuous_id
    have hi₀ : InjOn g₀ U := fun x hx y hy h => by
      simpa [g₀, hx, hy] using congrArg Subtype.val h
    have e : affineSimplexOn hg₀ a ha = SingularSimplex.ofMap s :=
      congrArg SingularSimplex.ofMap (ContinuousMap.ext fun t => dif_pos (ha t))
    have h := singularChainBoundary_single_affineSimplexOn_mem_compl (hg := hg₀) hi₀ a ha w hw 1
      (A := {p}) (singleton_subset_iff.2 ⟨_, affine_mem_openSimplex a ht₀, by
        rw [h₀]; exact dif_pos hq⟩)
    rwa [e] at h
  let α : homologyAlong ℤ ({p} : Set U) 3 := relChainClass ({p}ᶜ : Set U) 3 z
  have hpush : ∀ {Y : Type} [TopologicalSpace Y] (f : C(U, Y)) (hf : Function.Injective f),
      (homologyAlong.map ℤ f f.continuous hf p 3).hom α =
        relChainClass ({f p}ᶜ : Set Y) 3
          (Finsupp.single (SingularSimplex.ofMap (f.comp s)) 1) := by
    intro Y _ f hf
    have h := map_relChainClass f (S := ({p}ᶜ : Set U)) (T := ({f p}ᶜ : Set Y))
      (fun _ hy h => hy (hf h)) hz
    rw [singularChainPush_single_ofMap] at h
    exact h
  have hα : (homologyAlong.map ℤ (Subtype.val : U → Space) continuous_subtype_val
      Subtype.val_injective p 3).hom α = spaceClass q :=
    (hpush v Subtype.val_injective).trans
      ((hasSimplexClass_spaceClass q).relChainClass_eq isOpen_univ (injOn_id _) a
        (fun t => mem_univ _) t₀ ht₀ h₀ w hw hω)
  have hs : SingularSimplex.ofMap (r.comp s) = affineSimplexOn hg a haD :=
    congrArg SingularSimplex.ofMap (ContinuousMap.ext fun t => rfl)
  have hgα : (homologyAlong.map ℤ r r.continuous hri p 3).hom α =
      relChainClass ({g q}ᶜ : Set X) 3 (Finsupp.single (affineSimplexOn hg a haD) 1) := by
    rw [← hs]
    exact hpush r hri
  refine ⟨fun h => Carries.intro hU.isOpenEmbedding_subtypeVal p r.continuous hri α hα
    (hgα.trans h), fun h => hgα.symm.trans ?_⟩
  exact h.map_eq (w := p) hU.isOpenEmbedding_subtypeVal r.continuous hri α hα

/-- The open box under the patch. -/
def patchInterior : Set Space :=
  {q | q 0 ∈ Ioo (-1) 1 ∧ q 1 ∈ Ioo (1 / 2) 1 ∧ q 2 ∈ Ioo 0 1}

/-- The open box lies in the half-open one. -/
theorem patchInterior_subset : patchInterior ⊆ patchBox :=
  fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.le⟩

/-- A coordinate of three-space is continuous. -/
theorem continuous_coord (i : Fin 3) : Continuous fun q : Space => q i :=
  PiLp.continuous_apply 2 _ i

/-- The open box is open. -/
theorem isOpen_patchInterior : IsOpen patchInterior :=
  (isOpen_Ioo.preimage (continuous_coord 0)).inter
    ((isOpen_Ioo.preimage (continuous_coord 1)).inter (isOpen_Ioo.preimage (continuous_coord 2)))

/-- The open box is connected. -/
theorem isPreconnected_patchInterior : IsPreconnected patchInterior :=
  (((convex_Ioo (-1 : ℝ) 1).linear_preimage (PiLp.projₗ 2 (fun _ : Fin 3 => ℝ) 0)).inter
    (((convex_Ioo (1 / 2 : ℝ) 1).linear_preimage (PiLp.projₗ 2 (fun _ : Fin 3 => ℝ) 1)).inter
      ((convex_Ioo (0 : ℝ) 1).linear_preimage
        (PiLp.projₗ 2 (fun _ : Fin 3 => ℝ) 2)))).isPreconnected

/-- The centre of the open box. -/
theorem patchInterior_nonempty : (!₂[0, 3 / 4, 1 / 2] : Space) ∈ patchInterior :=
  ⟨⟨by simp, by simp⟩, ⟨by simp; norm_num, by simp; norm_num⟩, ⟨by simp, by simp; norm_num⟩⟩

variable {g f : ℕ}

/-- The patch of the top face lies in the model. -/
theorem mem_modelSurface_of_patch {q : Space} (hq : q ∈ patchBox) (h2 : q 2 = 1) :
    q ∈ modelSurface g f := by
  refine Or.inl (Or.inl ⟨q - vertical, ⟨?_, ?_, ?_, Or.inl ⟨?_, fun i => ?_⟩⟩, sub_add_cancel q _⟩)
  · simpa [vertical] using (abs_lt.2 ⟨hq.1.1, hq.1.2⟩).le
  · simpa [vertical, abs_le] using And.intro (by linarith [hq.2.1.1] : (-1 : ℝ) ≤ q 1) hq.2.1.2.le
  · simp [vertical, h2]
  · simp [vertical, h2]
  · refine le_trans ?_ (le_add_of_nonneg_left (sq_nonneg _))
    simp only [PiLp.sub_apply, vertical]
    norm_num
    nlinarith [hq.2.1.1]

variable {M : Type} [TopologicalSpace M]

/-- An open embedding of the box restricts to one of the open box. -/
theorem isOpenEmbedding_patchInterior {ψ : Space → M}
    (h : IsOpenEmbedding (patchBox.domRestrict ψ)) :
    IsOpenEmbedding (patchInterior.domRestrict ψ) :=
  h.comp (IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_inclusion patchInterior_subset) (inclusion_injective patchInterior_subset)
    fun U hU => by
      have e : inclusion patchInterior_subset '' U =
          Subtype.val ⁻¹' (Subtype.val '' U) := by
        ext q
        exact ⟨fun ⟨u, hu, e⟩ => ⟨u, hu, congrArg Subtype.val e⟩,
          fun ⟨u, hu, e⟩ => ⟨u, hu, Subtype.ext e⟩⟩
      rw [e]
      exact (isOpen_patchInterior.isOpenMap_subtype_val U hU).preimage continuous_subtype_val)

/-- An open embedding of the box carries the open box to the interior. -/
theorem mapsTo_interior_of_isOpenEmbedding {ψ : Space → M}
    (h : IsOpenEmbedding (patchBox.domRestrict ψ)) :
    MapsTo ψ patchInterior (manifoldInterior 3 M) := fun q hq =>
  (mem_manifoldInterior_iff_of_embedding isOpen_patchInterior (isOpenEmbedding_patchInterior h)
    hq).2 fun {_} => notMem_boundary_of_mem_source (OpenPartialHomeomorph.refl Space) (mem_univ q)

/-- **Patches which agree on the face agree**: a family of generators to which one open
embedding of the box carries the standard classes is one to which every open embedding with the
same values on the face carries them. -/
theorem carries_of_eqOn_face {ψ ψ' : Space → M} (hψ : ContinuousOn ψ patchBox)
    (he : IsOpenEmbedding (patchBox.domRestrict ψ))
    (he' : IsOpenEmbedding (patchBox.domRestrict ψ'))
    (hface : ∀ q ∈ patchBox, q 2 = 1 → ψ q = ψ' q)
    (hM : IsTopologicalManifold 3 M) {ν : ClassFamily 3 M}
    (hν : IsFamilyOn ν (manifoldInterior 3 M))
    (hc : ∀ q ∈ patchInterior, Carries spaceClass ν ψ' q) {q : Space} (hq : q ∈ patchInterior) :
    Carries spaceClass ν ψ q := by
  have hinj : InjOn ψ patchBox := injOn_iff_injective.2 he.injective
  have hinj' : InjOn ψ' patchBox := injOn_iff_injective.2 he'.injective
  have := hM.t2Space
  have := regularSpace_of_manifold hM
  let p₀ : Space := !₂[0, 3 / 4, 1]
  have hp₀ : p₀ ∈ patchBox :=
    ⟨⟨by simp [p₀], by simp [p₀]⟩, ⟨by simp [p₀]; norm_num, by simp [p₀]; norm_num⟩,
      ⟨by simp [p₀], by simp [p₀]⟩⟩
  have hp₀2 : p₀ 2 = 1 := by simp [p₀]
  have : Nonempty patchBox := ⟨⟨p₀, hp₀⟩⟩
  let e := he'.toOpenPartialHomeomorph _
  let k : Space → Space := fun x => (e.symm (ψ x) : Space)
  have hev : ψ ⁻¹' range (patchBox.domRestrict ψ') ∈ 𝓝[patchBox] p₀ := by
    refine (hψ p₀ hp₀).preimage_mem_nhdsWithin
      (he'.isOpen_range.mem_nhds ⟨⟨p₀, hp₀⟩, ?_⟩)
    exact (hface p₀ hp₀ hp₀2).symm
  obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  set r := min r₀ (1 / 8)
  have hr : 0 < r := lt_min hr₀ (by norm_num)
  set B := Metric.ball p₀ r
  have hcoord : ∀ x ∈ B, ∀ i, |x i - p₀ i| < 1 / 8 := fun x hx i =>
    lt_of_le_of_lt (le_trans (by simpa using PiLp.norm_apply_le (x - p₀) i)
      (dist_eq_norm x p₀).ge) (lt_of_lt_of_le hx (min_le_right _ _))
  have hbox : ∀ x ∈ B, x 2 ≤ 1 → x ∈ patchBox := fun x hx h2 => by
    have h0 := abs_lt.1 (hcoord x hx 0)
    have h1 := abs_lt.1 (hcoord x hx 1)
    have h2' := abs_lt.1 (hcoord x hx 2)
    simp [p₀] at h0 h1 h2'
    exact ⟨⟨by linarith [h0.1], by linarith [h0.2]⟩, ⟨by linarith [h1.1], by linarith [h1.2]⟩,
      ⟨by linarith [h2'.1], h2⟩⟩
  have hran : ∀ x ∈ B, x 2 ≤ 1 → ψ x ∈ range (patchBox.domRestrict ψ') := fun x hx h2 =>
    hball ⟨Metric.ball_subset_ball (min_le_left _ _) hx, hbox x hx h2⟩
  have hk : ∀ x ∈ B, x 2 ≤ 1 → ψ' (k x) = ψ x ∧ k x ∈ patchBox := fun x hx h2 => by
    obtain ⟨⟨y, hy⟩, hxy⟩ := hran x hx h2
    refine ⟨?_, (e.symm (ψ x)).2⟩
    show ψ' (e.symm (ψ x) : Space) = ψ x
    rw [← hxy]
    exact congrArg ψ' (congrArg Subtype.val
      (he'.toOpenPartialHomeomorph_left_inv (x := ⟨y, hy⟩)))
  have hkfix : ∀ x ∈ B, x 2 = 1 → k x = x := fun x hx h2 => by
    obtain ⟨e₁, hmem⟩ := hk x hx h2.le
    exact hinj' hmem (hbox x hx h2.le) (e₁.trans (hface x (hbox x hx h2.le) h2))
  have hklt : ∀ x ∈ B, x 2 < 1 → k x ∈ patchInterior := fun x hx h2 => by
    obtain ⟨e₁, hmem⟩ := hk x hx h2.le
    refine ⟨hmem.1, hmem.2.1, hmem.2.2.1, lt_of_le_of_ne hmem.2.2.2 fun h1 => ?_⟩
    have e₂ : ψ (k x) = ψ x := (hface _ hmem h1).trans e₁
    rw [hinj hmem (hbox x hx h2.le) e₂] at h1
    linarith
  have hkc : ContinuousOn k {x | x ∈ B ∧ x 2 ≤ 1} := by
    refine continuous_subtype_val.comp_continuousOn
      (e.continuousOn_symm.comp (hψ.mono fun x hx => hbox x hx.1 hx.2) ?_)
    intro x hx
    simpa [e] using hran x hx.1 hx.2
  classical
  let H : Space → Space := fun x => if x 2 ≤ 1 then k x else x
  have hHc : ContinuousOn H B := by
    refine ContinuousOn.if (fun x hx => ?_) (hkc.mono fun x hx => ⟨hx.1, ?_⟩) continuousOn_id
    · exact hkfix x hx.1 (frontier_le_subset_eq (continuous_coord 2) continuous_const hx.2)
    · exact (isClosed_le (continuous_coord 2) continuous_const).closure_subset hx.2
  have hHup : ∀ x ∈ B, 1 < x 2 → H x = x := fun x _ h2 => if_neg (not_le.2 h2)
  have hHdown : ∀ x ∈ B, x 2 ≤ 1 → (H x) 2 ≤ 1 := fun x hx h2 => by
    simpa [H, h2] using (hk x hx h2).2.2.2.2
  have hHi : InjOn H B := by
    intro x hx y hy hxy
    rcases le_or_gt (x 2) 1 with h1 | h1 <;> rcases le_or_gt (y 2) 1 with h2 | h2
    · simp only [H, if_pos h1, if_pos h2] at hxy
      exact hinj (hbox x hx h1) (hbox y hy h2)
        ((hk x hx h1).1.symm.trans ((congrArg ψ' hxy).trans (hk y hy h2).1))
    · have := hHdown x hx h1
      rw [hxy, hHup y hy h2] at this
      linarith
    · have := hHdown y hy h2
      rw [← hxy, hHup x hx h1] at this
      linarith
    · rwa [hHup x hx h1, hHup y hy h2] at hxy
  have hBo : IsOpen B := Metric.isOpen_ball
  have hHe : IsOpenEmbedding (B.domRestrict H) := by
    refine .of_continuous_injective_isOpenMap hHc.domRestrict hHi.injective fun O hO => ?_
    rw [show B.domRestrict H = H ∘ Subtype.val from rfl, image_comp]
    exact Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl (hBo.isOpenMap_subtype_val O hO)
      (hHc.mono (by rintro _ ⟨x, -, rfl⟩; exact x.2))
      (hHi.mono (by rintro _ ⟨x, -, rfl⟩; exact x.2))
  have hin : ∀ c : ℝ, |c - 1| < r → (!₂[0, 3 / 4, c] : Space) ∈ B := fun c hc' => by
    rw [Metric.mem_ball, EuclideanSpace.dist_eq, Fin.sum_univ_three]
    simpa [p₀, Real.dist_eq, Real.sqrt_sq_eq_abs] using hc'
  let qa : Space := !₂[0, 3 / 4, 1 + r / 2]
  let qb : Space := !₂[0, 3 / 4, 1 - r / 2]
  have ha2 : 1 < qa 2 := by simp [qa]; linarith
  have hb2 : qb 2 < 1 := by simp [qb]; linarith
  have ha : qa ∈ B := hin _ (by rw [abs_lt]; constructor <;> linarith)
  have hb : qb ∈ B := hin _ (by rw [abs_lt]; constructor <;> linarith)
  have hHa : Carries spaceClass spaceClass H qa :=
    (Carries.self spaceClass qa).congr (Filter.eventuallyEq_of_mem
      ((hBo.inter (isOpen_lt continuous_const (continuous_coord 2))).mem_nhds ⟨ha, ha2⟩)
      fun x hx => (hHup x hx.1 hx.2).symm)
  have hHb := LocalDegree.carries_of_carries
    (isFamilyOn_spaceClass.mono hBo (subset_univ _)) isFamilyOn_spaceClass
    (convex_ball p₀ r).isPreconnected hHe (mapsTo_univ _ _) ha hHa hb
  have hnear : B ∩ {x | x 2 < 1} ∈ 𝓝 qb :=
    (hBo.inter (isOpen_lt (continuous_coord 2) continuous_const)).mem_nhds ⟨hb, hb2⟩
  have hkb : Carries spaceClass spaceClass k qb := hHb.congr
    (Filter.eventuallyEq_of_mem hnear fun x hx => if_pos hx.2.le)
  have hψb : Carries spaceClass ν ψ qb := (hkb.comp (hc (k qb) (hklt qb hb hb2))).congr
    (Filter.eventuallyEq_of_mem hnear fun x hx => (hk x hx.1 hx.2.le).1)
  have hqb : qb ∈ patchInterior :=
    ⟨(hbox qb hb hb2.le).1, (hbox qb hb hb2.le).2.1, (hbox qb hb hb2.le).2.2.1, hb2⟩
  exact LocalDegree.carries_of_carries (isFamilyOn_spaceClass.mono isOpen_patchInterior
    (subset_univ _)) hν isPreconnected_patchInterior (isOpenEmbedding_patchInterior he)
    (mapsTo_interior_of_isOpenEmbedding he) hqb hψb hq

/-- An open embedding of the box under the patch which extends the parametrisation. -/
structure IsPatch (m : C(modelSurface g f, M)) (ψ : Space → M) : Prop where
  /-- It is continuous. -/
  continuousOn : ContinuousOn ψ patchBox
  /-- It is an open embedding. -/
  isOpenEmbedding : IsOpenEmbedding (patchBox.domRestrict ψ)
  /-- It extends the parametrisation. -/
  eq_param : ∀ (p : modelSurface g f) (q : patchBox),
    (q : Space) 2 = 1 → (p : Space) = q → m p = ψ q

namespace IsPatch

variable {m : C(modelSurface g f, M)} {ψ ψ' : Space → M}

/-- The box is embedded. -/
theorem injOn (h : IsPatch m ψ) : InjOn ψ patchBox :=
  injOn_iff_injective.2 h.isOpenEmbedding.injective

/-- On the patch it is the parametrisation. -/
theorem apply_eq_param (h : IsPatch m ψ) {q : Space} (hq : q ∈ patchBox) (h2 : q 2 = 1) :
    m ⟨q, mem_modelSurface_of_patch hq h2⟩ = ψ q :=
  h.eq_param _ ⟨q, hq⟩ h2 rfl

/-- The open box is openly embedded. -/
theorem isOpenEmbedding_interior (h : IsPatch m ψ) :
    IsOpenEmbedding (patchInterior.domRestrict ψ) :=
  isOpenEmbedding_patchInterior h.isOpenEmbedding

/-- The open box goes to the interior. -/
theorem mapsTo_interior (h : IsPatch m ψ) :
    MapsTo ψ patchInterior (manifoldInterior 3 M) :=
  mapsTo_interior_of_isOpenEmbedding h.isOpenEmbedding

/-- **All patches agree**: a family of generators to which one patch carries the standard classes
is one to which every patch carries them. -/
theorem carries_of_carries (h : IsPatch m ψ) (h' : IsPatch m ψ')
    (hM : IsTopologicalManifold 3 M) {ν : ClassFamily 3 M}
    (hν : IsFamilyOn ν (manifoldInterior 3 M))
    (hc : ∀ q ∈ patchInterior, Carries spaceClass ν ψ' q) {q : Space} (hq : q ∈ patchInterior) :
    Carries spaceClass ν ψ q :=
  carries_of_eqOn_face h.continuousOn h.isOpenEmbedding h'.isOpenEmbedding
    (fun _ hp h2 => (h.apply_eq_param hp h2).symm.trans (h'.apply_eq_param hp h2)) hM hν hc hq

end IsPatch

/-- Preservation of the orientation read on the interior of the box under the patch. -/
theorem preservesBoundaryOrientation_iff {o : TopManifold.Orientation 3 M}
    {m : C(modelSurface g f, M)} :
    PreservesBoundaryOrientation o m ↔
      ∃ ψ, IsPatch m ψ ∧ ∀ q ∈ patchInterior, Carries spaceClass (localClass o) ψ q := by
  constructor
  · rintro ⟨ψ, hψ, he, hp, hq⟩
    refine ⟨ψ, ⟨hψ, he, hp⟩, fun q hqD => ?_⟩
    obtain ⟨h, hcl⟩ := hq q (patchInterior_subset hqD) hqD.2.2.2
    rw [localClass_eq o ⟨ψ q, h⟩] at hcl
    exact (hasSimplexClass_iff_carries hψ (injOn_iff_injective.2 he.injective)
      isOpen_patchInterior patchInterior_subset hqD _).1 hcl
  · rintro ⟨ψ, h, hc⟩
    refine ⟨ψ, h.continuousOn, h.isOpenEmbedding, h.eq_param, fun q hq h2 => ?_⟩
    have hqD : q ∈ patchInterior := ⟨hq.1, hq.2.1, hq.2.2.1, h2⟩
    refine ⟨h.mapsTo_interior hqD, ?_⟩
    rw [localClass_eq o ⟨ψ q, h.mapsTo_interior hqD⟩]
    exact (hasSimplexClass_iff_carries h.continuousOn h.injOn isOpen_patchInterior
      patchInterior_subset hqD _).2 (hc q hqD)

/-- **The parametrisation fixes the orientation**: a homeomorphism which carries one parametrisation
to another preserves the orientations which these preserve. -/
theorem preservesOn_of_param {N : Type} [TopologicalSpace N] [CompactSpace M] [ConnectedSpace M]
    (hM : IsTopologicalManifold 3 M) (hN : IsTopologicalManifold 3 N)
    {o : TopManifold.Orientation 3 M} {o' : TopManifold.Orientation 3 N}
    {m : C(modelSurface g f, M)} {m' : C(modelSurface g f, N)}
    (ho : PreservesBoundaryOrientation o m) (ho' : PreservesBoundaryOrientation o' m')
    (F : M ≃ₜ N) (hF : ∀ p, F (m p) = m' p) : o.PreservesOn o' F univ := by
  have := hM.t2Space
  have := hN.t2Space
  have := regularSpace_of_manifold hN
  obtain ⟨ψ, hψ, hc⟩ := preservesBoundaryOrientation_iff.1 ho
  obtain ⟨ψ', hψ', hc'⟩ := preservesBoundaryOrientation_iff.1 ho'
  have hFψ : IsPatch m' (F ∘ ψ) :=
    ⟨F.continuous.comp_continuousOn hψ.continuousOn, F.isOpenEmbedding.comp hψ.isOpenEmbedding,
      fun p q h2 hpq => (hF p).symm.trans (congrArg F (hψ.eq_param p q h2 hpq))⟩
  let q₀ : Space := !₂[0, 3 / 4, 1 / 2]
  have hat : Carries (localClass o) (localClass o') F (ψ q₀) :=
    Carries.of_comp isOpen_patchInterior patchInterior_nonempty hψ.isOpenEmbedding_interior
      (hc q₀ patchInterior_nonempty) (hFψ.carries_of_carries hψ' hN (isFamilyOn_localClass o' hN)
        hc' patchInterior_nonempty)
  have hFU : ∀ U : Set M, IsOpen U → IsOpenEmbedding (U.domRestrict F) := fun U hU =>
    F.isOpenEmbedding.comp hU.isOpenEmbedding_subtypeVal
  rw [preservesOn_iff hM hN isOpen_univ (hFU _ isOpen_univ)]
  intro x _ hx
  exact LocalDegree.carries_of_carries (isFamilyOn_localClass o hM) (isFamilyOn_localClass o' hN)
    (isPreconnected_iff_preconnectedSpace.2
      hM.pathConnectedSpace_manifoldInterior.connectedSpace.toPreconnectedSpace)
    (hFU _ (LocalDegree.isOpen_manifoldInterior hM))
    (fun y hy => (mem_manifoldInterior_iff_of_embedding isOpen_univ (hFU _ isOpen_univ)
      (mem_univ y)).2 hy) (hψ.mapsTo_interior patchInterior_nonempty) hat hx

/-- The patch of the top face, cut out of the model by open conditions. -/
theorem coord_two_eq_one {p : modelSurface g f} (h0 : (p : Space) 0 ∈ Ioo (-1) 1)
    (h1 : (p : Space) 1 ∈ Ioo (1 / 2) 1) (h2 : 1 / 2 < (p : Space) 2) : (p : Space) 2 = 1 := by
  have htube : ∀ (n : ℕ) (i : Fin n) (q : Space), coreDistSq n i q = (1 / 12) ^ 2 →
      q 1 ^ 2 ≤ (1 / 12) ^ 2 := fun n i q e =>
    e ▸ le_add_of_nonneg_left (sq_nonneg (√(handleCoord n i q ^ 2 + q 2 ^ 2) - 1 / 4))
  rcases p.2 with (⟨q, hq, e⟩ | hside) | ⟨q, hq, e⟩
  · rcases hq.2.2.2 with ⟨hq2, -⟩ | ⟨i, hi⟩
    · simp [← e, hq2, vertical]
    · have := htube g i q hi
      simp [← e, vertical] at h1
      nlinarith
  · have hlt : max |(p : Space) 0| |(p : Space) 1| < 1 :=
      max_lt (abs_lt.2 ⟨h0.1, h0.2⟩) (abs_lt.2 ⟨by linarith [h1.1], h1.2⟩)
    exact absurd hside.1 hlt.ne
  · simp [← e, vertical] at h1 h2
    rcases hq.2.2.2 with ⟨hq2, -⟩ | ⟨i, hi⟩
    · linarith
    · have := htube f i q hi
      nlinarith

/-- A boundary collar squeezed into a neighbourhood of the boundary. -/
theorem exists_boundaryCollar_subset [CompactSpace M] (hM : IsTopologicalManifold 3 M) {O : Set M}
    (hO : IsOpen O) (hbO : boundary 3 M ⊆ O) :
    ∃ k : C(boundary 3 M × I, M), IsClosedEmbedding k ∧ (∀ p, k (p, 0) = p) ∧
      IsOpen (k '' {q | (q.2 : ℝ) < 1}) ∧ range k ⊆ O := by
  have := hM.t2Space
  obtain ⟨k, hk, hk0, -, hkopen⟩ := exists_boundaryCollar hM
  have : CompactSpace (boundary 3 M) :=
    isCompact_iff_compactSpace.1 hM.isClosed_boundary.isCompact
  obtain ⟨U, V, -, hV, hU, h0V, hUV⟩ := generalized_tube_lemma
    (isCompact_univ (X := boundary 3 M)) (isCompact_singleton (x := (0 : I)))
    (hO.preimage k.continuous) (fun q hq => by
      obtain ⟨p, t⟩ := q
      obtain rfl : t = 0 := hq.2
      show k (p, 0) ∈ O
      rw [hk0 p]
      exact hbO p.2)
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 hV 0 (h0V rfl)
  set ε := min (r / 2) 1
  have hε : 0 < ε := lt_min (by linarith) one_pos
  have hεmem : ∀ t : I, ε * (t : ℝ) ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨mul_nonneg hε.le t.2.1, mul_le_one₀ (min_le_right _ _) t.2.1 t.2.2⟩
  let sq : C(boundary 3 M × I, boundary 3 M × I) :=
    ⟨fun q => (q.1, ⟨ε * (q.2 : ℝ), hεmem q.2⟩), by fun_prop⟩
  have hsq : Function.Injective sq := fun p q e => by
    simp only [sq, ContinuousMap.coe_mk, Prod.mk.injEq, Subtype.mk.injEq, mul_eq_mul_left_iff] at e
    exact Prod.ext e.1 (Subtype.ext (e.2.resolve_right hε.ne'))
  have him : (k.comp sq) '' {q | (q.2 : ℝ) < 1} = k '' {q | (q.2 : ℝ) < ε} := by
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨sq q, mul_lt_of_lt_one_right hε hq, rfl⟩
    · rintro ⟨⟨p, t⟩, ht, rfl⟩
      refine ⟨(p, ⟨(t : ℝ) / ε, div_nonneg t.2.1 hε.le, (div_le_one hε).2 (le_of_lt ht)⟩),
        (div_lt_one hε).2 ht, congrArg k (Prod.ext rfl (Subtype.ext ?_))⟩
      exact mul_div_cancel₀ _ hε.ne'
  refine ⟨k.comp sq, (k.comp sq).continuous.isClosedEmbedding (hk.injective.comp hsq), fun p => ?_,
    ?_, ?_⟩
  · show k (p, _) = _
    rw [show (⟨ε * ((0 : I) : ℝ), hεmem 0⟩ : I) = 0 from Subtype.ext (by simp)]
    exact hk0 p
  · rw [him]
    obtain ⟨W, hW, hWk⟩ := hk.isEmbedding.isInducing.isOpen_iff.1
      (isOpen_lt (by fun_prop) continuous_const :
        IsOpen {q : boundary 3 M × I | (q.2 : ℝ) < ε})
    rw [show k '' {q | (q.2 : ℝ) < ε} = k '' {q | (q.2 : ℝ) < 1} ∩ W from ?_]
    · exact hkopen.inter hW
    rw [← hWk]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨⟨q, lt_of_lt_of_le (show (q.2 : ℝ) < ε from (Set.ext_iff.1 hWk q).1 hq)
        (min_le_right _ _), rfl⟩, hq⟩
    · rintro _ ⟨⟨q, -, rfl⟩, hq⟩
      exact ⟨q, hq, rfl⟩
  · rintro _ ⟨q, rfl⟩
    refine hUV ⟨hU (mem_univ _), hrV ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    simp only [sq, ContinuousMap.coe_mk, Set.Icc.coe_zero, sub_zero]
    rw [abs_of_nonneg (hεmem q.2).1]
    calc ε * (q.2 : ℝ) ≤ ε * 1 := mul_le_mul_of_nonneg_left q.2.2.2 hε.le
      _ ≤ r / 2 := by rw [mul_one]; exact min_le_left _ _
      _ < r := by linarith

/-- **A patch of a face exists in every neighbourhood of the boundary**: a collar gives one. The
face is given by a map `F` of the box into the model, its values forming the part of the model in
the open set `O`, on which `G` recovers the two coordinates. -/
theorem exists_facePatch_subset [CompactSpace M] (hM : IsTopologicalManifold 3 M)
    {m : C(modelSurface g f, M)} (hm : IsEmbedding m) (hr : range m = manifoldBoundary 3 M)
    {N : Set M} (hN : IsOpen N) (hbN : boundary 3 M ⊆ N) {F G : Space → Space}
    (hFc : Continuous F) (hGc : Continuous G) {O : Set Space} (hO' : IsOpen O)
    (hF : ∀ q ∈ patchBox, F q ∈ modelSurface g f) (hFO : ∀ q ∈ patchBox, F q ∈ O)
    (hGF : ∀ q ∈ patchBox, G (F q) 0 = q 0 ∧ G (F q) 1 = q 1)
    (hOF : ∀ p : modelSurface g f, (p : Space) ∈ O →
      G p 0 ∈ Ioo (-1) 1 ∧ G p 1 ∈ Ioo (1 / 2) 1 ∧
        ∀ q : Space, q 0 = G p 0 → q 1 = G p 1 → F q = p) :
    ∃ ψ : Space → M, ContinuousOn ψ patchBox ∧ IsOpenEmbedding (patchBox.domRestrict ψ) ∧
      (∀ (p : modelSurface g f) (q : Space), q ∈ patchBox → q 2 = 1 → (p : Space) = F q →
        m p = ψ q) ∧ MapsTo ψ patchBox N := by
  classical
  obtain ⟨k, hk, hk0, hkopen, hkN⟩ := exists_boundaryCollar_subset hM hN hbN
  let e : modelSurface g f ≃ₜ boundary 3 M := hm.toHomeomorph.trans (Homeomorph.setCongr hr)
  let d : modelSurface g f := modelTop g f (surfaceBasepoint g)
  let pt : Space → modelSurface g f := fun q =>
    if h : F q ∈ modelSurface g f then ⟨F q, h⟩ else d
  have hpt : ∀ q ∈ patchBox, (pt q : Space) = F q := fun q hq => by
    simp [pt, hF q hq]
  let j : patchBox → boundary 3 M × I := fun q =>
    (e (pt q), projIcc 0 1 zero_le_one (1 - (q : Space) 2))
  have hj2 : ∀ q : patchBox, ((j q).2 : ℝ) = 1 - (q : Space) 2 := fun q => by
    simp only [j]
    rw [projIcc_of_mem _ ⟨by linarith [q.2.2.2.2], by linarith [q.2.2.2.1]⟩]
  have hjc : Continuous j := by
    refine (e.continuous.comp ?_).prodMk (continuous_projIcc.comp
      (continuous_const.sub ((continuous_coord 2).comp continuous_subtype_val)))
    rw [IsInducing.subtypeVal.continuous_iff]
    have e' : (Subtype.val ∘ fun q : patchBox => pt q) = fun q : patchBox => F q :=
      funext fun q => hpt q q.2
    rw [e']
    exact hFc.comp continuous_subtype_val
  let back : boundary 3 M × I → Space := fun p =>
    !₂[G (e.symm p.1) 0, G (e.symm p.1) 1, 1 - (p.2 : ℝ)]
  have hback : ∀ q, back (j q) = q := fun q => by
    obtain ⟨h0, h1⟩ := hGF q q.2
    ext i
    fin_cases i <;> simp [back, hj2] <;> simp [j, hpt q q.2, h0, h1]
  have hje : IsEmbedding j := IsEmbedding.of_comp hjc (g := back) (by fun_prop) (by
    rw [show back ∘ j = Subtype.val from funext hback]
    exact IsEmbedding.subtypeVal)
  refine ⟨fun q => k (e (pt q), projIcc 0 1 zero_le_one (1 - q 2)),
    continuousOn_iff_continuous_domRestrict.2 (k.continuous.comp hjc),
      ⟨hk.isEmbedding.comp hje, ?_⟩, fun p q hq h2 hpq => ?_, fun q _ => hkN (mem_range_self _)⟩
  · let T : Set (boundary 3 M × I) := {p | (p.2 : ℝ) < 1}
    let S : Set (boundary 3 M × I) := {p | (e.symm p.1 : Space) ∈ O} ∩ T
    have hrange : range j = S := by
      ext p
      constructor
      · rintro ⟨q, rfl⟩
        refine ⟨?_, ?_⟩
        · show (e.symm (e (pt q)) : Space) ∈ O
          rw [e.symm_apply_apply, hpt q q.2]
          exact hFO q q.2
        · show ((j q).2 : ℝ) < 1
          linarith [hj2 q, q.2.2.2.1]
      · rintro ⟨hp, ht : (p.2 : ℝ) < 1⟩
        obtain ⟨h0, h1, heq⟩ := hOF (e.symm p.1) hp
        have hq : back p ∈ patchBox :=
          ⟨by simpa [back] using h0, by simpa [back] using h1,
            by simpa [back] using ⟨ht, p.2.2.1⟩⟩
        refine ⟨⟨back p, hq⟩, Prod.ext ?_ (Subtype.ext ?_)⟩
        · apply e.symm.injective
          simp only [j, Homeomorph.symm_apply_apply]
          exact Subtype.ext ((hpt _ hq).trans (heq _ (by simp [back]) (by simp [back])))
        · rw [hj2]
          simp [back]
    obtain ⟨W, hW, hWk⟩ := hk.isEmbedding.isInducing.isOpen_iff.1
      ((hO'.preimage (continuous_subtype_val.comp (e.symm.continuous.comp continuous_fst))).inter
        (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const) : IsOpen S)
    have himg : range (k ∘ j) = k '' T ∩ W := by
      rw [range_comp, hrange]
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨⟨p, hp.2, rfl⟩, (Set.ext_iff.1 hWk p).2 hp⟩
      · rintro ⟨⟨p, -, rfl⟩, hy⟩
        exact ⟨p, (Set.ext_iff.1 hWk p).1 hy, rfl⟩
    exact himg ▸ hkopen.inter hW
  · have hp : pt q = p := Subtype.ext ((hpt q hq).trans hpq.symm)
    simp only [hp, h2, sub_self, projIcc_left]
    exact (hk0 (e p)).symm

/-- **A patch exists in every neighbourhood of the boundary**. -/
theorem exists_isPatch_subset [CompactSpace M] (hM : IsTopologicalManifold 3 M)
    {m : C(modelSurface g f, M)} (hm : IsEmbedding m) (hr : range m = manifoldBoundary 3 M)
    {O : Set M} (hO : IsOpen O) (hbO : boundary 3 M ⊆ O) :
    ∃ ψ, IsPatch m ψ ∧ MapsTo ψ patchBox O := by
  let top : Space → Space := fun q => !₂[q 0, q 1, 1]
  have htop : ∀ q : patchBox, (q : Space) 2 = 1 → top q = q := fun q h2 => by
    ext i
    fin_cases i <;> simp [top, h2]
  obtain ⟨ψ, hc, he, hp, hO'⟩ := exists_facePatch_subset hM hm hr hO hbO (F := top) (G := id)
    (by fun_prop) continuous_id
    (O := {p : Space | p 0 ∈ Ioo (-1) 1 ∧ p 1 ∈ Ioo (1 / 2) 1 ∧ 1 / 2 < p 2})
    ((isOpen_Ioo.preimage (continuous_coord 0)).inter
      ((isOpen_Ioo.preimage (continuous_coord 1)).inter
        (isOpen_lt continuous_const (continuous_coord 2))))
    (fun q hq => mem_modelSurface_of_patch (q := top q) ⟨by simpa [top] using hq.1,
      by simpa [top] using hq.2.1, by simp [top], by simp [top]⟩ (by simp [top]))
    (fun q hq => ⟨by simpa [top] using hq.1, by simpa [top] using hq.2.1,
      by simp [top]; norm_num⟩)
    (fun q _ => by simp [top])
    fun p hp => ⟨hp.1, hp.2.1, fun q h0 h1 => by
      ext i
      fin_cases i <;> simp [top, h0, h1, coord_two_eq_one hp.1 hp.2.1 hp.2.2]⟩
  exact ⟨ψ, ⟨hc, he, fun p q h2 hpq => hp p q q.2 h2 (hpq.trans (htop q h2).symm)⟩, hO'⟩

/-- **A patch exists**. -/
theorem exists_isPatch [CompactSpace M] (hM : IsTopologicalManifold 3 M)
    {m : C(modelSurface g f, M)} (hm : IsEmbedding m) (hr : range m = manifoldBoundary 3 M) :
    ∃ ψ, IsPatch m ψ :=
  (exists_isPatch_subset hM hm hr isOpen_univ (subset_univ _)).imp fun _ h => h.1

/-- **An orientation preserved by the parametrisation exists** on an orientable manifold. -/
theorem exists_preservesBoundaryOrientation [CompactSpace M] (hM : IsTopologicalManifold 3 M)
    {m : C(modelSurface g f, M)} (hm : IsEmbedding m) (hr : range m = manifoldBoundary 3 M)
    (ho : Nonempty (TopManifold.Orientation 3 M)) :
    ∃ o : TopManifold.Orientation 3 M, PreservesBoundaryOrientation o m := by
  have := hM.t2Space
  have := regularSpace_of_manifold hM
  obtain ⟨o⟩ := ho
  obtain ⟨ψ, hψ⟩ := exists_isPatch hM hm hr
  rcases carries_or_carries_neg (isFamilyOn_spaceClass.mono isOpen_patchInterior (subset_univ _))
    (isFamilyOn_localClass o hM) isPreconnected_patchInterior hψ.isOpenEmbedding_interior
    hψ.mapsTo_interior with h | h
  · exact ⟨o, preservesBoundaryOrientation_iff.2 ⟨ψ, hψ, h⟩⟩
  · obtain ⟨o', ho'⟩ := exists_orientation hM (isFamilyOn_localClass o hM).neg
    exact ⟨o', preservesBoundaryOrientation_iff.2 ⟨ψ, hψ,
      fun q hq => (h q hq).congr_target (ho' _ (hψ.mapsTo_interior hq)).symm⟩⟩

/-- Equivalence of cobordisms is a homeomorphism which carries the parametrisation. -/
theorem Cobordism.equivalent_of_homeomorph {M N : Cobordism g f} (F : M.carrier ≃ₜ N.carrier)
    (hF : ∀ p, F (M.param p) = N.param p) : M.Equivalent N :=
  have := M.compactSpace
  have := M.connectedSpace
  ⟨F, hF, preservesOn_of_param M.isTopologicalManifold N.isTopologicalManifold
    M.preservesBoundaryOrientation N.preservesBoundaryOrientation F hF⟩

/-- An open embedding of a neighbourhood of the boundary, connected in the interior, which keeps
the parametrisation preserves the orientations. -/
theorem Cobordism.preservesOn_of_param {M N : Cobordism g f} {C : Set M.carrier} (hC : IsOpen C)
    (hb : boundary 3 M.carrier ⊆ C)
    (hCc : IsPreconnected (C ∩ manifoldInterior 3 M.carrier)) {φ : M.carrier → N.carrier}
    (hφ : IsOpenEmbedding (C.domRestrict φ)) (hm : ∀ p, φ (M.param p) = N.param p) :
    M.orientation.PreservesOn N.orientation φ C := by
  have := M.compactSpace
  have hM := M.isTopologicalManifold
  have hN := N.isTopologicalManifold
  have := hM.t2Space
  have := hN.t2Space
  have := regularSpace_of_manifold hM
  have := regularSpace_of_manifold hN
  obtain ⟨ψ, hψ, hψC⟩ := exists_isPatch_subset hM M.isEmbedding_param M.range_param hC hb
  obtain ⟨ψ₀, hψ₀, hc₀⟩ := preservesBoundaryOrientation_iff.1 M.preservesBoundaryOrientation
  obtain ⟨ψ', hψ', hc'⟩ := preservesBoundaryOrientation_iff.1 N.preservesBoundaryOrientation
  have hφψ : IsPatch N.param (φ ∘ ψ) := by
    let ψC : patchBox → C := fun q => ⟨ψ q, hψC q.2⟩
    have hψCe : IsOpenEmbedding ψC :=
      IsOpenEmbedding.of_comp _ hC.isOpenEmbedding_subtypeVal hψ.isOpenEmbedding
    exact ⟨(continuousOn_iff_continuous_domRestrict.2 hφ.continuous).comp hψ.continuousOn hψC,
      hφ.comp hψCe, fun p q h2 hpq => (hm p).symm.trans (congrArg φ (hψ.eq_param p q h2 hpq))⟩
  let q₀ : Space := !₂[0, 3 / 4, 1 / 2]
  have hq₀ := patchInterior_nonempty
  have hI := LocalDegree.isOpen_manifoldInterior hM
  have hat : Carries (localClass M.orientation) (localClass N.orientation) φ (ψ q₀) :=
    Carries.of_comp isOpen_patchInterior hq₀ hψ.isOpenEmbedding_interior
      (hψ.carries_of_carries hψ₀ hM (isFamilyOn_localClass _ hM) hc₀ hq₀)
      (hφψ.carries_of_carries hψ' hN (isFamilyOn_localClass _ hN) hc' hq₀)
  have hsub : IsOpenEmbedding ((C ∩ manifoldInterior 3 M.carrier).domRestrict φ) :=
    hφ.comp (IsOpenEmbedding.of_comp (inclusion inter_subset_left)
      hC.isOpenEmbedding_subtypeVal (hC.inter hI).isOpenEmbedding_subtypeVal)
  rw [preservesOn_iff hM hN hC hφ]
  intro x hxC hxI
  exact LocalDegree.carries_of_carries
    ((isFamilyOn_localClass _ hM).mono (hC.inter hI) inter_subset_right)
    (isFamilyOn_localClass _ hN) hCc hsub
    (fun y hy => (mem_manifoldInterior_iff_of_embedding hC hφ hy.1).2 hy.2)
    ⟨hψC (patchInterior_subset hq₀), hψ.mapsTo_interior hq₀⟩ hat ⟨hxC, hxI⟩

end FiniteTypeFoundations
