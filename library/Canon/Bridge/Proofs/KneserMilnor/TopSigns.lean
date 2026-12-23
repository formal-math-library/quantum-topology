/-
Positive and negative coordinates in oriented topological three-manifolds.
-/
import Canon.Bridge.Proofs.KneserMilnor.DiscTheorem
import Canon.Bridge.Proofs.KneserMilnor.TopOrientation
import Canon.Lemmas.TopManifold.Inversion
import Canon.TopManifold.ConnectedSum

/-!
# Positive and negative coordinates

One family of generators of the local homology of space, lifted to every universe, decides whether
coordinates `κ : ℝ³ → M` of an oriented three-manifold are positive or negative.  The reflection
in a plane, the antipodal map and the inversion in the unit sphere reverse the family; homotheties
of positive ratio and moves keep orientations.

* `KneserMilnor.stdClass`, `KneserMilnor.IsPositive o κ`, `KneserMilnor.IsNegative o κ`.
* `KneserMilnor.carries_reflect`, `KneserMilnor.carries_inversion`.
* `KneserMilnor.opposite_of_glued`: the two charts of a connected sum have opposite signs.
* `KneserMilnor.IsMove.preservesOn`: moves preserve orientations.
-/

open AlgebraicTopology Set Filter Topology TopManifold Metric DoubleModels Module

noncomputable section

universe u

namespace KneserMilnor

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Space in the universe `u`. -/
abbrev Space3 : Type u := ULift.{u} E3

/-- A map of space, lifted to the universe `u`. -/
def liftMap (g : E3 → E3) : Space3.{u} → Space3.{u} := fun x => ULift.up (g x.down)

/-- The lift of an open embedding is an open embedding. -/
theorem isOpenEmbedding_liftMap {g : E3 → E3} (hg : IsOpenEmbedding g) :
    IsOpenEmbedding (liftMap.{u} g) :=
  Homeomorph.ulift.symm.isOpenEmbedding.comp (hg.comp Homeomorph.ulift.isOpenEmbedding)

/-- The lift of an open embedding of an open set is an open embedding of the lifted set. -/
theorem isOpenEmbedding_domRestrict_down {X : Type*} [TopologicalSpace X] {S : Set E3}
    {g : E3 → X} (hg : IsOpenEmbedding (S.domRestrict g)) :
    IsOpenEmbedding ((ULift.down ⁻¹' S : Set Space3.{u}).domRestrict (g ∘ ULift.down)) :=
  hg.comp ((Homeomorph.ulift.{u, 0} : Space3.{u} ≃ₜ E3).subtype fun _ => Iff.rfl).isOpenEmbedding

/-- Space is three-dimensional in every universe. -/
theorem finrank_space3 : finrank ℝ Space3.{u} = 3 := by
  rw [(ULift.moduleEquiv (R := ℝ) (M := E3)).finrank_eq, finrank_euclideanSpace_fin]

/-- Space has a family of generators of its local homology. -/
theorem exists_isFamilyOn_univ :
    ∃ μ : ClassFamily 3 Space3.{u}, IsFamilyOn μ univ := by
  obtain ⟨μ₀, h₀⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source ℤ
    (OpenPartialHomeomorph.refl Space3.{u}) (mem_univ (0 : Space3.{u})) finrank_space3
  obtain ⟨μ, -, hμ, hb⟩ :=
    homologyAlong.exists_isLocallyConsistent_of_singleton ℤ (0 : Space3.{u}) 3 μ₀
  have hv : IsOpenEmbedding (Subtype.val : ↥(univ : Set Space3.{u}) → Space3.{u}) :=
    isOpen_univ.isOpenEmbedding_subtypeVal
  obtain ⟨ω, hω⟩ := homologyAlong.exists_map_eq (R := ℤ) _ hv μ
  refine ⟨μ, isOpen_univ, fun x _ => ⟨OpenPartialHomeomorph.refl _, mem_univ x⟩, ω,
    hμ.of_map_eq _ hv hω, fun p => ?_, hω⟩
  refine (span_singleton_apply_eq_top_iff _ (homologyAlong.bijective_map ℤ _ hv p 3) _).1 ?_
  rw [hω]
  exact (span_singleton_eq_top_iff_bijective_smul (hb h₀ _) _).2 (hb h₀ _)

/-- The family of generators of space that decides the signs. -/
def stdClass : ClassFamily 3 Space3.{u} := exists_isFamilyOn_univ.choose

/-- The chosen family is a family of generators. -/
theorem isFamilyOn_stdClass : IsFamilyOn stdClass.{u} univ := exists_isFamilyOn_univ.choose_spec

/-- The chosen family on an open set. -/
theorem isFamilyOn_stdClass_of_isOpen {U : Set Space3.{u}} (hU : IsOpen U) :
    IsFamilyOn stdClass.{u} U :=
  isFamilyOn_stdClass.mono hU (subset_univ U)

/-- The lift of a set is preconnected with it. -/
theorem isPreconnected_preimage_down {S : Set E3} (hS : IsPreconnected S) :
    IsPreconnected (ULift.down ⁻¹' S : Set Space3.{u}) := by
  rw [show (ULift.down ⁻¹' S : Set Space3.{u}) = ULift.up '' S from
    Set.ext fun x => ⟨fun h => ⟨x.down, h, rfl⟩, fun ⟨y, hy, h⟩ => h ▸ hy⟩]
  exact hS.image _ continuous_uliftUp.continuousOn

/-- Space is preconnected in every universe. -/
theorem isPreconnected_univ_space3 : IsPreconnected (univ : Set Space3.{u}) :=
  isPreconnected_preimage_down (S := univ) isPreconnected_univ

/-- The complement of a point of space is preconnected. -/
theorem isPreconnected_compl_point (a : E3) :
    IsPreconnected (ULift.down ⁻¹' ({a}ᶜ : Set E3) : Set Space3.{u}) :=
  isPreconnected_preimage_down (isConnected_compl_singleton_of_one_lt_rank (by
    rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) a).isPreconnected

/-- An injective continuous map of space carries the family everywhere to itself, or everywhere
to its negative. -/
theorem carries_liftMap_dichotomy {g : E3 → E3} (hg : IsOpenEmbedding g) :
    (∀ x : Space3.{u}, Carries stdClass stdClass (liftMap g) x) ∨
      ∀ x : Space3.{u}, Carries stdClass (-stdClass) (liftMap g) x :=
  (carries_or_carries_neg isFamilyOn_stdClass isFamilyOn_stdClass isPreconnected_univ_space3
    ((isOpenEmbedding_liftMap hg).comp isOpen_univ.isOpenEmbedding_subtypeVal)
    (mapsTo_univ _ _)).imp (fun h x => h x (mem_univ x)) fun h x => h x (mem_univ x)

/-- The square of an open embedding of space keeps the family. -/
theorem carries_liftMap_comp_self {g : E3 → E3} (hg : IsOpenEmbedding g) (x : Space3.{u}) :
    Carries stdClass stdClass (liftMap (g ∘ g)) x := by
  rcases carries_liftMap_dichotomy.{u} hg with h | h
  · exact (h x).comp (h _)
  · have := (h x).comp (h (liftMap g x)).neg
    rwa [neg_neg] at this

/-- Reflecting the affine simplex at the mirror. -/
theorem carries_reflect_at :
    ∃ q : Space3.{u}, Carries stdClass (-stdClass) (liftMap (reflect 3)) q := by
  have : ContinuousSMul ℝ Space3.{u} := IsBoundedSMul.continuousSMul
  let L : E3 ≃ₗ[ℝ] Space3.{u} := ULift.moduleEquiv.symm
  let a : Fin 4 → Space3.{u} := L ∘ reflectSimplex 2
  let w : Basis (Fin 3) ℝ Space3.{u} := (reflectSimplexBasis 2).map L
  have hw : ∀ i, w i = a i.succ - a 0 := fun i => by
    simp [w, a, reflectSimplexBasis_apply, map_sub]
  have haff : ∀ (b : Fin 4 → E3) (t : stdSimplex ℝ (Fin 4)),
      SingularSimplex.affine (L ∘ b) t = L (SingularSimplex.affine b t) := fun b t => by
    simp [SingularSimplex.affine_apply, map_sum, map_smul]
  set q := SingularSimplex.affine a (stdSimplexCentre 2) with hqdef
  have hq : q ∈ openSimplex a := affine_mem_openSimplex _ fun k => by
    rw [stdSimplexCentre_apply]; positivity
  have hRq : liftMap (reflect 3) q = q := by
    rw [hqdef, haff]
    exact congrArg ULift.up (reflect_affine_reflectSimplex_centre 2)
  let R : C(Space3.{u}, Space3.{u}) :=
    ⟨liftMap (reflect 3), (isOpenEmbedding_liftMap
      (reflectHomeomorph 3).isOpenEmbedding).continuous⟩
  obtain ⟨c, hc⟩ := (relativeHomology.bijective_smul_ofSimplex_affine ℤ a w hw hq).2 (stdClass q)
  dsimp only at hc
  have hface : ∀ (i : Fin 4) (x : stdSimplex ℝ (Fin 3)),
      SingularSimplex.affine a (stdFace i x) ∈ ({q}ᶜ : Set Space3.{u}) := fun i x hx =>
    affine_notMem_openSimplex a w hw ⟨i, stdFace_apply_self i x⟩ ((show _ = q from hx) ▸ hq)
  have hRa : R.comp (SingularSimplex.affine a) = SingularSimplex.affine (a ∘ Equiv.swap 0 1) := by
    ext t : 1
    rw [ContinuousMap.comp_apply, haff, show a ∘ Equiv.swap 0 1 =
      L ∘ (reflect 3 ∘ reflectSimplex 2) by
        rw [reflect_comp_reflectSimplex]; rfl, haff, ← reflect_comp_affine]
    rfl
  have hswap := relativeHomology.ofSimplex_affine_swap ℤ a (B := ({q}ᶜ : Set Space3.{u}))
    (fun j v hv t ht => affine_notMem_openSimplex_of_forall_ne a w hw j v hv t
      ((show _ = q from ht) ▸ hq))
  have key : ∀ (y : Space3.{u}) (_ : y = q) (hm : MapsTo R ({q}ᶜ : Set Space3.{u}) {y}ᶜ),
      (relativeHomology.map ℤ R (subset_univ ({q}ᶜ : Set Space3.{u}))
        (subset_univ ({y}ᶜ : Set Space3.{u})) (mapsTo_univ _ _) hm 3).hom (stdClass q) =
        -stdClass y := by
    rintro y rfl hm
    rw [← hc, LinearMap.map_smul,
      relativeHomology.map_ofSimplex ℤ _ 3 R _ _ hm _ (fun _ => mem_univ _)
      (isCycle_toRelativeChainComplex_ofSimplex ℤ _ _ _ 2 _ (fun _ => mem_univ _) hface), hRa,
      hswap]
    module
  exact ⟨q, Carries.intro (f := liftMap (reflect 3)) IsOpenEmbedding.id q R.continuous
    (isOpenEmbedding_liftMap (reflectHomeomorph 3).isOpenEmbedding).injective (stdClass q)
    (homologyAlong.map_eq_of_eq_id ℤ id _ _ (fun _ => rfl) _ q) (key _ hRq _)⟩

/-- **The reflection reverses the family of space.** -/
theorem carries_reflect (x : Space3.{u}) :
    Carries stdClass (-stdClass) (liftMap (reflect 3)) x := by
  obtain ⟨q, hq⟩ := carries_reflect_at.{u}
  exact carries_of_carries isFamilyOn_stdClass isFamilyOn_stdClass.neg isPreconnected_univ_space3
    ((isOpenEmbedding_liftMap (reflectHomeomorph 3).isOpenEmbedding).comp
      isOpen_univ.isOpenEmbedding_subtypeVal) (mapsTo_univ _ _) (mem_univ q) hq (mem_univ x)

/-- A homothety of positive ratio keeps the family. -/
theorem carries_smul {a : ℝ} (ha : 0 < a) (x : Space3.{u}) :
    Carries stdClass stdClass (liftMap fun v => a • v) x := by
  have h := carries_liftMap_comp_self.{u}
    (Homeomorph.smulOfNeZero (α := E3) (Real.sqrt a) (by positivity)).isOpenEmbedding x
  rwa [show (Homeomorph.smulOfNeZero (α := E3) (Real.sqrt a) (by positivity) : E3 → E3) ∘
      Homeomorph.smulOfNeZero (α := E3) (Real.sqrt a) (by positivity) = fun v => a • v from
    funext fun v => by simp [smul_smul, Real.mul_self_sqrt ha.le]] at h

/-- The quarter turn about the first axis. -/
def quarterTurn : E3 ≃ₜ E3 where
  toFun x := !₂[x 0, -(x 2), x 1]
  invFun x := !₂[x 0, x 2, -(x 1)]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- **The antipodal map reverses the family of space.** -/
theorem carries_neg_id (x : Space3.{u}) :
    Carries stdClass (-stdClass) (liftMap fun v => -v) x := by
  have h1 := carries_liftMap_comp_self.{u} quarterTurn.isOpenEmbedding x
  have h := h1.comp (carries_reflect _)
  rwa [show liftMap.{u} (reflect 3) ∘ liftMap (quarterTurn ∘ quarterTurn) = liftMap fun v => -v
    from funext fun v => congrArg ULift.up (by
      ext i; fin_cases i <;> simp [liftMap, quarterTurn, reflect_apply_of_ne, reflect_apply_zero])]
      at h

/-- The inversion is the reflection seen in the inversion about `-e₀`. -/
theorem inversion_basisZero_conj {x : E3} (hx0 : x ≠ 0) (hxe : x ≠ -basisZero 3) :
    TopManifold.inversion (basisZero 3) (EuclideanGeometry.inversion 0 1 x) =
      reflect 3 (TopManifold.inversion (basisZero 3) x) := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx0
  have hι : EuclideanGeometry.inversion 0 1 x = (1 / ‖x‖) ^ 2 • x := by
    simp [EuclideanGeometry.inversion_def]
  have hιe : EuclideanGeometry.inversion 0 1 x ≠ -basisZero 3 := fun h => hxe (by
    have := congrArg (EuclideanGeometry.inversion (0 : E3) 1) h
    rw [EuclideanGeometry.inversion_inversion _ one_ne_zero] at this
    rw [this, EuclideanGeometry.inversion_def]
    simp [norm_basisZero])
  have hD : ‖EuclideanGeometry.inversion 0 1 x + basisZero 3‖ ^ 2 =
      ‖x + basisZero 3‖ ^ 2 / ‖x‖ ^ 2 := by
    rw [hι, norm_add_sq_real, norm_add_sq_real, norm_smul, inner_smul_left, norm_basisZero]
    simp
    field_simp
    ring
  have hD0 := norm_add_ne_zero_of_ne_neg hxe
  ext i
  by_cases hi : i = 0
  · subst hi
    rw [reflect_apply_zero, inversion_basisZero_zero hιe, inversion_basisZero_zero hxe, hD, hι,
      norm_smul]
    simp
    field_simp
    ring
  · rw [reflect_apply_of_ne _ _ hi, inversion_basisZero_of_ne _ hi, inversion_basisZero_of_ne _ hi,
      hD, hι]
    simp
    field_simp

/-- The inversion in the unit sphere is an open embedding of punctured space. -/
theorem isOpenEmbedding_inversion :
    IsOpenEmbedding (({0}ᶜ : Set E3).domRestrict (EuclideanGeometry.inversion 0 1)) := by
  let e : OpenPartialHomeomorph E3 E3 :=
    { toFun := EuclideanGeometry.inversion 0 1
      invFun := EuclideanGeometry.inversion 0 1
      source := {0}ᶜ
      target := {0}ᶜ
      map_source' := fun x hx => by simpa [EuclideanGeometry.inversion_eq_center] using hx
      map_target' := fun x hx => by simpa [EuclideanGeometry.inversion_eq_center] using hx
      left_inv' := fun x _ => EuclideanGeometry.inversion_inversion _ one_ne_zero x
      right_inv' := fun x _ => EuclideanGeometry.inversion_inversion _ one_ne_zero x
      open_source := isOpen_compl_singleton
      open_target := isOpen_compl_singleton
      continuousOn_toFun := continuousOn_const.inversion continuousOn_const continuousOn_id
        fun x hx => hx
      continuousOn_invFun := continuousOn_const.inversion continuousOn_const continuousOn_id
        fun x hx => hx }
  exact e.isOpenEmbedding_restrict

/-- **The inversion in the unit sphere reverses the family of space.** -/
theorem carries_inversion {x : Space3.{u}} (hx : x.down ≠ 0) :
    Carries stdClass (-stdClass) (liftMap (EuclideanGeometry.inversion 0 1)) x := by
  set p := basisZero 3
  let C : Space3.{u} → Space3.{u} := liftMap (TopManifold.inversion p)
  let U : Set Space3.{u} := ULift.down ⁻¹' ({-p}ᶜ : Set E3)
  have hU : IsOpen U := isOpen_compl_singleton.preimage continuous_uliftDown
  have hC : IsOpenEmbedding (U.domRestrict C) :=
    Homeomorph.ulift.symm.isOpenEmbedding.comp
      (isOpenEmbedding_domRestrict_down (inversionChart p).isOpenEmbedding_restrict)
  -- off `-e₀`
  have key : ∀ y : Space3.{u}, y.down ≠ 0 → y.down ≠ -p →
      Carries stdClass (-stdClass) (liftMap (EuclideanGeometry.inversion 0 1)) y := by
    intro y hy0 hye
    have hCy : (C y).down ≠ -p := inversion_ne hye
    have hιe : EuclideanGeometry.inversion 0 1 y.down ≠ -p := fun h => hye (by
      have := congrArg (EuclideanGeometry.inversion (0 : E3) 1) h
      rw [EuclideanGeometry.inversion_inversion _ one_ne_zero] at this
      rw [this, EuclideanGeometry.inversion_def]
      simp [p, norm_basisZero])
    have hconj := inversion_basisZero_conj hy0 hye
    have hrC : (liftMap (reflect 3) (C y)).down ≠ -p := by
      show reflect 3 (TopManifold.inversion p y.down) ≠ -p
      rw [← hconj]
      exact inversion_ne hιe
    have hev : C ∘ liftMap (reflect 3) ∘ C =ᶠ[𝓝 y]
        liftMap (EuclideanGeometry.inversion 0 1) := by
      have hopen : IsOpen {z : Space3.{u} | z.down ≠ 0 ∧ z.down ≠ -p} :=
        (isOpen_ne.inter isOpen_ne).preimage continuous_uliftDown
      filter_upwards [hopen.mem_nhds ⟨hy0, hye⟩] with z hz
      refine congrArg ULift.up ?_
      show TopManifold.inversion p (reflect 3 (TopManifold.inversion p z.down)) = _
      rw [← inversion_basisZero_conj hz.1 hz.2]
      refine inversion_inversion fun h => hz.2 ?_
      have := congrArg (EuclideanGeometry.inversion (0 : E3) 1) h
      rw [EuclideanGeometry.inversion_inversion _ one_ne_zero] at this
      rw [this, EuclideanGeometry.inversion_def]
      simp [p, norm_basisZero]
    rcases carries_or_carries_neg (isFamilyOn_stdClass_of_isOpen hU) isFamilyOn_stdClass
      (isPreconnected_compl_point (-p)) hC (mapsTo_univ _ _) with h | h
    · exact (((h y hye).comp (carries_reflect _)).comp (h _ hrC).neg).congr hev
    · have h' := ((h y hye).comp (carries_reflect (C y)).neg)
      rw [neg_neg] at h'
      exact (h'.comp (h _ hrC)).congr hev
  -- everywhere off the origin
  let V : Set Space3.{u} := ULift.down ⁻¹' ({0}ᶜ : Set E3)
  have hV : IsOpen V := isOpen_compl_singleton.preimage continuous_uliftDown
  have hp : p ≠ 0 := fun h => by
    have h1 : ‖p‖ = 1 := norm_basisZero
    simp [h] at h1
  have hpp : p ≠ -p := fun h => hp (by
    have : (2 : ℝ) • p = 0 := by rw [two_smul]; nth_rw 2 [h]; exact add_neg_cancel p
    simpa using this)
  exact carries_of_carries (isFamilyOn_stdClass_of_isOpen hV) isFamilyOn_stdClass.neg
    (isPreconnected_compl_point 0)
    (Homeomorph.ulift.symm.isOpenEmbedding.comp
      (isOpenEmbedding_domRestrict_down isOpenEmbedding_inversion))
    (mapsTo_univ _ _) (x₀ := ⟨p⟩) hp (key ⟨p⟩ hp hpp) hx

section Signs

variable {M : Type u} [TopologicalSpace M] (o : TopManifold.Orientation 3 M)

/-- Coordinates are positive when they carry the family of space to the orientation. -/
def IsPositive (κ : E3 → M) : Prop :=
  ∀ x : Space3.{u}, Carries stdClass (localClass o) (κ ∘ ULift.down) x

/-- Coordinates are negative when they carry the opposite family to the orientation. -/
def IsNegative (κ : E3 → M) : Prop :=
  ∀ x : Space3.{u}, Carries (-stdClass) (localClass o) (κ ∘ ULift.down) x

variable {o} {κ : E3 → M} (hM : IsTopologicalManifold 3 M) (hκ : IsOpenEmbedding κ)

include hκ in
/-- Coordinates lie in the interior. -/
theorem mem_manifoldInterior_of_chart (x : E3) : κ x ∈ manifoldInterior 3 M := fun {_} h =>
  notMem_boundary_of_mem_source (hκ.toOpenPartialHomeomorph κ).symm (by simp) h

include hM hκ in
/-- Coordinates are positive or negative. -/
theorem isPositive_or_isNegative : IsPositive o κ ∨ IsNegative o κ := by
  have := hM.t2Space
  have := regularSpace_of_manifold hM
  rcases carries_or_carries_neg isFamilyOn_stdClass (isFamilyOn_localClass o hM)
    isPreconnected_univ_space3 ((hκ.comp Homeomorph.ulift.{u, 0}.isOpenEmbedding).comp
      isOpen_univ.isOpenEmbedding_subtypeVal)
    (f := κ ∘ ULift.down) (fun x _ => mem_manifoldInterior_of_chart hκ _) with h | h
  · exact .inl fun x => h x (mem_univ x)
  · refine .inr fun x => ?_
    have := (h x (mem_univ x)).neg
    rwa [neg_neg] at this

include hM hκ in
/-- Coordinates are not both positive and negative. -/
theorem not_isNegative_of_isPositive (h : IsPositive o κ) : ¬IsNegative o κ := by
  intro h'
  have := hM.t2Space
  have h'' := (h' ⟨0⟩).neg
  rw [neg_neg] at h''
  exact (isFamilyOn_localClass o hM).ne_neg (mem_manifoldInterior_of_chart hκ _)
    ((h ⟨0⟩).unique h'')

include hM hκ in
/-- One point shows coordinates to be positive. -/
theorem isPositive_of_carries {x : Space3.{u}}
    (h : Carries stdClass (localClass o) (κ ∘ ULift.down) x) : IsPositive o κ := by
  refine (isPositive_or_isNegative hM hκ).resolve_right fun h' => ?_
  have := hM.t2Space
  have h'' := (h' x).neg
  rw [neg_neg] at h''
  exact (isFamilyOn_localClass o hM).ne_neg (mem_manifoldInterior_of_chart hκ _) (h.unique h'')

include hM hκ in
/-- One point shows coordinates to be negative. -/
theorem isNegative_of_carries {x : Space3.{u}}
    (h : Carries (-stdClass) (localClass o) (κ ∘ ULift.down) x) : IsNegative o κ := by
  refine (isPositive_or_isNegative hM hκ).resolve_left fun h' => ?_
  have := hM.t2Space
  have h'' := h.neg
  rw [neg_neg] at h''
  exact (isFamilyOn_localClass o hM).ne_neg (mem_manifoldInterior_of_chart hκ _)
    ((h' x).unique h'')

/-- A change of coordinates that keeps the family of space keeps positivity. -/
theorem IsPositive.comp (h : IsPositive o κ) {g : E3 → E3}
    (hg : ∀ x, Carries stdClass.{u} stdClass (liftMap g) x) : IsPositive o (κ ∘ g) :=
  fun x => (hg x).comp (h (liftMap g x))

/-- A change of coordinates that keeps the family of space keeps negativity. -/
theorem IsNegative.comp (h : IsNegative o κ) {g : E3 → E3}
    (hg : ∀ x, Carries stdClass.{u} stdClass (liftMap g) x) : IsNegative o (κ ∘ g) :=
  fun x => (hg x).neg.comp (h (liftMap g x))

/-- A change of coordinates that reverses the family of space makes positive ones negative. -/
theorem IsPositive.comp_neg (h : IsPositive o κ) {g : E3 → E3}
    (hg : ∀ x, Carries stdClass.{u} (-stdClass) (liftMap g) x) : IsNegative o (κ ∘ g) := by
  intro x
  have := (hg x).neg
  rw [neg_neg] at this
  exact this.comp (h (liftMap g x))

/-- A change of coordinates that reverses the family of space makes negative ones positive. -/
theorem IsNegative.comp_neg (h : IsNegative o κ) {g : E3 → E3}
    (hg : ∀ x, Carries stdClass.{u} (-stdClass) (liftMap g) x) : IsPositive o (κ ∘ g) :=
  fun x => (hg x).comp (h (liftMap g x))

/-- Negative numbers as factors of homotheties reverse the family of space. -/
theorem carries_smul_of_neg {a : ℝ} (ha : a < 0) (x : Space3.{u}) :
    Carries stdClass (-stdClass) (liftMap fun v => a • v) x := by
  have h := (carries_smul.{u} (neg_pos.2 ha) x).comp (carries_neg_id _)
  rwa [show liftMap.{u} (fun v => -v) ∘ liftMap (fun v => (-a) • v) = liftMap fun v => a • v from
    funext fun v => congrArg ULift.up (by simp [liftMap])] at h

end Signs

/-- **The two charts of a connected sum have opposite signs**, read at a point of the overlap. -/
theorem opposite_of_glued {A B P : OrientedManifold.{u} 3} {i₁ : E3 → A.carrier}
    {i₂ : E3 → B.carrier} {j₁ : A.carrier → P.carrier} {j₂ : B.carrier → P.carrier}
    (hi₁ : IsOpenEmbedding i₁) (hi₂ : IsOpenEmbedding i₂)
    (hj₁ : IsOpenEmbedding (({i₁ 0}ᶜ : Set A.carrier).domRestrict j₁))
    (hj₂ : IsOpenEmbedding (({i₂ 0}ᶜ : Set B.carrier).domRestrict j₂))
    (hp₁ : A.orientation.PreservesOn P.orientation j₁ {i₁ 0}ᶜ)
    (hp₂ : B.orientation.PreservesOn P.orientation j₂ {i₂ 0}ᶜ)
    (hglue : ∀ x : E3, x ≠ 0 → j₁ (i₁ x) = j₂ (i₂ (EuclideanGeometry.inversion 0 1 x))) :
    IsPositive A.orientation i₁ ∧ IsNegative B.orientation i₂ ∨
      IsNegative A.orientation i₁ ∧ IsPositive B.orientation i₂ := by
  have hA := A.isTopologicalManifold
  have hB := B.isTopologicalManifold
  have hP := P.isTopologicalManifold
  have := hA.t2Space
  have := hB.t2Space
  have := hP.t2Space
  set x : Space3.{u} := ⟨basisZero 3⟩
  have hx : x.down ≠ 0 := fun h => by
    simpa [show (basisZero 3 : E3) = 0 from h] using norm_basisZero (n := 3)
  set y : Space3.{u} := liftMap (EuclideanGeometry.inversion 0 1) x
  have hy : y.down ≠ 0 := by
    simpa [y, liftMap, EuclideanGeometry.inversion_eq_center] using hx
  have hne₁ : i₁ x.down ∈ ({i₁ 0}ᶜ : Set A.carrier) := fun h => hx (hi₁.injective h)
  have hne₂ : i₂ y.down ∈ ({i₂ 0}ᶜ : Set B.carrier) := fun h => hy (hi₂.injective h)
  have h₁ := (preservesOn_iff hA hP isOpen_compl_singleton hj₁).1 hp₁ _ hne₁
    (mem_manifoldInterior_of_chart hi₁ _)
  have h₂ := (preservesOn_iff hB hP isOpen_compl_singleton hj₂).1 hp₂ _ hne₂
    (mem_manifoldInterior_of_chart hi₂ _)
  have hev : (j₂ ∘ i₂ ∘ ULift.down) ∘ liftMap (EuclideanGeometry.inversion 0 1) =ᶠ[𝓝 x]
      j₁ ∘ i₁ ∘ ULift.down := by
    filter_upwards [(isOpen_ne.preimage continuous_uliftDown).mem_nhds hx] with z hz
    exact (hglue z.down hz).symm
  have hint : (j₁ ∘ i₁ ∘ ULift.down) x ∈ manifoldInterior 3 P.carrier :=
    (mem_manifoldInterior_iff_of_embedding isOpen_compl_singleton hj₁ hne₁).2
      (mem_manifoldInterior_of_chart hi₁ _)
  have hne := (isFamilyOn_localClass P.orientation hP).ne_neg hint
  rcases isPositive_or_isNegative hA hi₁ (o := A.orientation) with p₁ | n₁ <;>
    rcases isPositive_or_isNegative hB hi₂ (o := B.orientation) with p₂ | n₂
  · exact absurd (((p₁ x).comp h₁).unique
      (((carries_inversion hx).comp ((p₂ y).comp h₂).neg).congr hev)) hne
  · exact .inl ⟨p₁, n₂⟩
  · exact .inr ⟨n₁, p₂⟩
  · have a₁ := (((n₁ x).comp h₁).neg)
    rw [neg_neg] at a₁
    exact absurd ((((carries_inversion hx).comp ((n₂ y).comp h₂)).congr hev).unique a₁) hne

/-- A homeomorphism supported in a coordinate space keeps every orientation. -/
theorem preservesOn_of_supported {M : Type u} [TopologicalSpace M]
    (hM : IsTopologicalManifold 3 M) (o : TopManifold.Orientation 3 M) {r : M ≃ₜ M} {e : E3 → M}
    {K : Set E3} (he : IsOpenEmbedding e) (hK : IsCompact K) (hr : ∀ y ∉ e '' K, r y = y) :
    o.PreservesOn o r univ := by
  have := hM.t2Space
  have := regularSpace_of_manifold hM
  refine (preservesOn_iff hM hM isOpen_univ
    (r.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal)).2 fun x _ hx => ?_
  have hcl : IsClosed (e '' K) := (hK.image he.continuous).isClosed
  have hout : ∀ y ∉ e '' K, Carries (localClass o) (localClass o) r y := fun y hy =>
    (Carries.self (localClass o) y).congr (by
      filter_upwards [hcl.isOpen_compl.mem_nhds hy] with z hz
      exact (hr z hz).symm)
  by_cases hxe : x ∈ range e
  · obtain ⟨p, hp⟩ := (ne_univ_iff_exists_notMem K).1 hK.ne_univ
    have hp' : e p ∉ e '' K := fun ⟨q, hq, hqp⟩ => hp (he.injective hqp ▸ hq)
    have hfam := isFamilyOn_localClass o hM
    have hsub : range e ⊆ manifoldInterior 3 M :=
      range_subset_iff.2 (mem_manifoldInterior_of_chart he)
    exact carries_of_carries (hfam.mono he.isOpen_range hsub) hfam
      (isPreconnected_range he.continuous)
      (r.isOpenEmbedding.comp he.isOpen_range.isOpenEmbedding_subtypeVal)
      (fun y hy => (mem_manifoldInterior_iff_of_embedding isOpen_univ
        (r.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal) (mem_univ y)).2 (hsub hy))
      (mem_range_self p) (hout _ hp') hxe
  · exact hout x fun h => hxe (image_subset_range e K h)

/-- **Moves keep every orientation.** -/
theorem IsMove.preservesOn {M : Type u} [TopologicalSpace M] (hM : IsTopologicalManifold 3 M)
    (o : TopManifold.Orientation 3 M) {U : Set M} {g : M ≃ₜ M} (hg : IsMove U g) :
    o.PreservesOn o g univ := by
  have := hM.t2Space
  have hiff := fun h : M ≃ₜ M => preservesOn_iff (o := o) (o' := o) hM hM isOpen_univ
    (h.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal)
  induction hg with
  | refl => exact (hiff _).2 fun x _ _ => Carries.self _ x
  | @step g r e K _ he _ hK hr ih =>
    refine (hiff _).2 fun x hx hxi => ?_
    have hgx : g x ∈ manifoldInterior 3 M := (mem_manifoldInterior_iff_of_embedding isOpen_univ
      (g.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal) hx).2 hxi
    exact ((hiff g).1 ih x hx hxi).comp
      ((hiff r).1 (preservesOn_of_supported hM o he hK hr) (g x) (mem_univ _) hgx)

end KneserMilnor
