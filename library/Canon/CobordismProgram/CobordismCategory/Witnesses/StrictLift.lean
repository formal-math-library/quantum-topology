import Canon.AlgebraicTopology.Bordism.GMTW.Cobordism
import Canon.CobordismProgram.StructuredFamily
import Canon.CobordismProgram.TangentialStructure
import Canon.Lemmas.Bordism.Higher.Calculus
import Canon.Lemmas.Bordism.Higher.EmbeddedImage
import Canon.Lemmas.Bordism.Higher.TangentSpace
import Canon.Lemmas.CobordismProgram.StructuredFamily

/-!
# Strict lifts of the Gauss map are structures

Let `θ : X → BO(d)` be a tangential structure. A manifold embedded in `ℝ^N × ℝ`, properly over the
line, with a map `g` to `X` such that the plane `θ (g w)` is the tangent space at `w`, has a bundle
map from its tangent bundle to `θ*γ_d`, which sends each tangent vector to itself. So its interior
part is a structured family without parameters. Its graph depends only on the set of the pairs of a
point of `ℝ^∞` and its image in `X`.

## Main definitions

* `CobordismProgram.StrictLift.liftGraph θ Gr`: the graph of that bundle map.
* `CobordismProgram.StrictLift.IsLift I θ e g`: the embedding `e` has the strict lift `g`.

## Main results

* `CobordismProgram.StrictLift.IsLift.isStructuredFamily`
-/

open Bundle HigherBord Manifold Set Topology Function Filter
open scoped ContDiff

noncomputable section

namespace CobordismProgram.StrictLift

/-! ### Coordinates -/

/-- A vector of `ℝ^∞ × ℝ` as a vector of `ℝ^∞`, the time first. -/
def timeFirst (v : (ℕ → ℝ) × (Fin 1 → ℝ)) : ℕ → ℝ
  | 0 => v.2 0
  | n + 1 => v.1 n

theorem timeFirst_injective : Injective timeFirst := fun _ _ h =>
  Prod.ext (funext fun n => congrFun h (n + 1))
    (funext fun i => Subsingleton.elim 0 i ▸ congrFun h 0)

theorem continuous_timeFirst : Continuous timeFirst :=
  continuous_pi fun n => by
    cases n with
    | zero => exact (continuous_apply 0).comp continuous_snd
    | succ n => exact (continuous_apply n).comp continuous_fst

theorem continuous_extendZero (N : ℕ) : Continuous (extendZero N) := continuous_pi fun n => by
  unfold extendZero
  split_ifs with h
  · exact continuous_apply _
  · exact continuous_const

variable {N : ℕ}

/-- The coordinates of a point of `ℝ^N × ℝ`. -/
def place (N : ℕ) : (EuclideanSpace ℝ (Fin N) × ℝ) ≃L[ℝ] (Fin N → ℝ) × (Fin 1 → ℝ) :=
  (EuclideanSpace.equiv (Fin N) ℝ).prodCongr (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm

theorem place_snd (v : EuclideanSpace ℝ (Fin N) × ℝ) (i : Fin 1) : (place N v).2 i = v.2 := by
  simp [place]

theorem coe_ambient (v : EuclideanSpace ℝ (Fin N) × ℝ) :
    ⇑(GMTW.ambient N v) = timeFirst (extendZero N (place N v).1, (place N v).2) := by
  funext n
  cases n with
  | zero =>
    simp [GMTW.ambient, timeFirst, place, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_of_notMem_range]
  | succ n =>
    simp [GMTW.ambient, timeFirst, place, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_apply Nat.succ_injective, TopCat.finiteCoordinates_apply, extendZero]

theorem ambient_injective (N : ℕ) : Injective (GMTW.ambient N) := fun v w h => by
  have h1 := timeFirst_injective ((coe_ambient v).symm.trans ((congrArg _ h).trans (coe_ambient w)))
  exact (place N).injective (Prod.ext (extendZero_injective N (congrArg Prod.fst h1))
    (congrArg Prod.snd h1 :))

/-! ### The image of an embedding -/

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E₀ H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

/-- The tangent space of the image of an embedding at an interior point is the image of the
differential. -/
theorem tangentSpace_range_of_isInteriorPoint [FiniteDimensional ℝ E₀] [IsManifold I ∞ W]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {e : W → E}
    (he : ContMDiff I 𝓘(ℝ, E) ∞ e)
    (hemb : IsClosedEmbedding e) (hd : ∀ w, Injective (mfderiv I 𝓘(ℝ, E) e w)) {w : W}
    (hw : I.IsInteriorPoint w) :
    tangentSpace (range e) (e w) = (mfderiv I 𝓘(ℝ, E) e w).toLinearMap.range := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨c, F, hc, hF⟩ := exists_isLocalEquation_range_of_isInteriorPoint he hemb hd hw
  refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
  · rintro _ ⟨v, rfl⟩
    refine mem_tangentSpace_iff.2 fun c F ⟨hF, _, U, hU, hwU, hM⟩ => ?_
    have h0 : F ∘ e =ᶠ[𝓝 w] fun _ => 0 := by
      filter_upwards [he.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds hwU)] with y hy
      exact (hM.subset ⟨mem_range_self y, hy⟩).1
    have h1 := h0.mfderiv_eq (I := I) (I' := 𝓘(ℝ, Fin c → ℝ))
    rw [mfderiv_const, mfderiv_comp w (hF.contMDiff.mdifferentiable (by simp) _)
      (he.mdifferentiable (by simp) w), mfderiv_eq_fderiv] at h1
    exact DFunLike.congr_fun h1 v
  · have h := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ F (e w) : E →ₗ[ℝ] Fin c → ℝ)
    rw [LinearMap.range_eq_top.mpr hF.2.1, finrank_top, Module.finrank_fin_fun,
      ← tangentSpace_eq_ker hF (mem_range_self w)] at h
    have h' : Module.finrank ℝ (tangentSpace (range e) (e w)) = Module.finrank ℝ E₀ := by omega
    exact (LinearMap.finrank_range_of_inj (hd w)).trans h'.symm

/-- A point of `ℝ^N × ℝ` in the ambient space of a family without parameters. -/
def inAmbient (N : ℕ) (v : EuclideanSpace ℝ (Fin N) × ℝ) : Ambient N 1 0 :=
  ((place N v).1, (place N v).2, fun _ => 1)

/-- The linear part of `inAmbient`. -/
def inAmbientLinear (N : ℕ) : (EuclideanSpace ℝ (Fin N) × ℝ) →L[ℝ] Ambient N 1 0 :=
  ((ContinuousLinearMap.fst ℝ _ _).comp (place N).toContinuousLinearMap).prod
    (((ContinuousLinearMap.snd ℝ _ _).comp (place N).toContinuousLinearMap).prod 0)

theorem inAmbient_eq (v : EuclideanSpace ℝ (Fin N) × ℝ) :
    inAmbient N v = inAmbientLinear N v + (0, 0, fun _ => 1) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [inAmbient, inAmbientLinear]

/-- The part over `Ω` of the image of an embedding, in the total space of the families without
parameters. -/
def imageOver (e : W → EuclideanSpace ℝ (Fin N) × ℝ) (Ω : Set ((Fin 1 → ℝ) × ExtSimplex 0)) :
    Set (Total N 1 0) :=
  {x | x.2 ∈ Ω ∧ ∃ w, place N (e w) = (x.1, x.2.1)}

omit [TopologicalSpace W] in
/-- A point of the total space and its point in the ambient space. -/
theorem place_eq_iff {e : W → EuclideanSpace ℝ (Fin N) × ℝ} {x : Total N 1 0} {w : W} :
    place N (e w) = (x.1, x.2.1) ↔ inAmbient N (e w) = x.toAmbient := by
  have h1 : x.2.2.1 = fun _ => 1 := funext fun i => by
    simpa [Subsingleton.elim (α := Fin 1) i 0] using x.2.2.2
  exact ⟨fun h => Prod.ext (congrArg Prod.fst h :) (Prod.ext (congrArg Prod.snd h :) h1.symm),
    fun h => Prod.ext (congrArg (fun y => y.1) h :) (congrArg (fun y => y.2.1) h :)⟩

omit [TopologicalSpace W] in
theorem image_imageOver (e : W → EuclideanSpace ℝ (Fin N) × ℝ)
    (Ω : Set ((Fin 1 → ℝ) × ExtSimplex 0)) :
    Total.toAmbient '' imageOver e Ω =
      range (fun w => inAmbient N (e w)) ∩ {y | (y.2.1, ExtSimplex.vertex 0) ∈ Ω} := by
  have hΩ : ∀ x : Total N 1 0, (x.toAmbient.2.1, ExtSimplex.vertex 0) ∈ Ω ↔ x.2 ∈ Ω := fun x => by
    rw [Subsingleton.elim (ExtSimplex.vertex 0) x.2.2]
    rfl
  ext y
  constructor
  · rintro ⟨x, ⟨hx, w, hw⟩, rfl⟩
    exact ⟨⟨w, place_eq_iff.1 hw⟩, (hΩ x).2 hx⟩
  · rintro ⟨⟨w, rfl⟩, hw⟩
    let x : Total N 1 0 := ((place N (e w)).1, (place N (e w)).2, ExtSimplex.vertex 0)
    have h : inAmbient N (e w) = x.toAmbient := place_eq_iff.1 rfl
    exact ⟨x, ⟨hw, w, rfl⟩, h.symm⟩

/-! ### Strict lifts -/

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d))

/-- The graph of the bundle map of a strict lift: each tangent vector goes to itself, in the plane
that `θ` gives at the image in `X`. -/
def liftGraph (Gr : Set ((ℕ →₀ ℝ) × X)) :
    Set (GraphInf (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) 1 0) :=
  {z | (∃ p : ℕ →₀ ℝ, (p, z.2.proj) ∈ Gr ∧ ⇑p = timeFirst (z.1.1.1, z.1.1.2.1)) ∧
    ⇑(TangentialFibre.vec z.2.snd) = timeFirst z.1.2}

variable {θ} in
/-- Points of `θ*γ_d` with the same base point and the same vector of `ℝ^∞` are equal. -/
theorem eq_of_vec_eq {q q' : TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ)}
    (h : q.proj = q'.proj) (hv : TangentialFibre.vec q.snd = TangentialFibre.vec q'.snd) :
    q = q' := by
  obtain ⟨c, v⟩ := q
  obtain ⟨c', v'⟩ := q'
  obtain rfl : c = c' := h
  exact congrArg (TotalSpace.mk c) (TangentialFibre.vec_injective hv)

variable (I) in
/-- A smooth embedding of a manifold in `ℝ^N × ℝ`, proper over the line, and a map `g` to `X` such
that `θ (g w)` is the tangent space at `w`. -/
structure IsLift (e : W → EuclideanSpace ℝ (Fin N) × ℝ) (g : C(W, X)) : Prop where
  contMDiff : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N) × ℝ) ∞ e
  injective : Injective e
  isProperMap : IsProperMap fun w => (e w).2
  injective_mfderiv : ∀ w, Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N) × ℝ) e w)
  plane_eq : ∀ w, (θ (g w)).1 = Submodule.map (GMTW.ambient N)
    (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N) × ℝ) e w).toLinearMap.range

namespace IsLift

variable {θ} {e : W → EuclideanSpace ℝ (Fin N) × ℝ} {g : C(W, X)}
  {Ω : Set ((Fin 1 → ℝ) × ExtSimplex 0)}

/-- The differential in the ambient space. -/
theorem mfderiv_inAmbient (h : IsLift I θ e g) (w : W) (u : TangentSpace I w) :
    mfderiv I 𝓘(ℝ, Ambient N 1 0) (fun w => inAmbient N (e w)) w u =
      inAmbientLinear N (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N) × ℝ) e w u) := by
  have h1 : HasFDerivAt (inAmbient N) (inAmbientLinear N) (e w) := by
    rw [funext (inAmbient_eq (N := N))]
    exact (inAmbientLinear N).hasFDerivAt.add_const _
  exact DFunLike.congr_fun (h1.hasMFDerivAt.comp w
    ((h.contMDiff w).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv u

theorem contMDiff_inAmbient (h : IsLift I θ e g) :
    ContMDiff I 𝓘(ℝ, Ambient N 1 0) ∞ fun w => inAmbient N (e w) := by
  simp only [inAmbient_eq]
  exact ((inAmbientLinear N).contMDiff.comp h.contMDiff).add contMDiff_const

theorem injective_mfderiv_inAmbient (h : IsLift I θ e g) (w : W) :
    Injective (mfderiv I 𝓘(ℝ, Ambient N 1 0) (fun w => inAmbient N (e w)) w) := fun u u' hu => by
  have h1 := (h.mfderiv_inAmbient w u).symm.trans (hu.trans (h.mfderiv_inAmbient w u'))
  exact h.injective_mfderiv w ((place N).injective
    (Prod.ext (congrArg (fun y => y.1) h1) (congrArg (fun y => y.2.1) h1)))

theorem isClosedEmbedding_inAmbient (h : IsLift I θ e g) :
    IsClosedEmbedding fun w => inAmbient N (e w) := by
  have hc := h.contMDiff_inAmbient.continuous
  refine .of_continuous_injective_isClosedMap hc (fun w w' hw => h.injective ((place N).injective
    (Prod.ext (congrArg (fun y => y.1) hw) (congrArg (fun y => y.2.1) hw)))) ?_
  refine (isProperMap_of_comp_of_t2 hc
    ((continuous_apply 0).comp (continuous_fst.comp continuous_snd)) ?_).isClosedMap
  convert h.isProperMap using 1
  exact funext fun w => place_snd (e w) 0

variable [FiniteDimensional ℝ E₀] [IsManifold I ∞ W]

/-- The tangent space of the image at an interior point. -/
theorem tangentSpace_eq (h : IsLift I θ e g) (hΩ : IsOpen Ω) {x : Total N 1 0} (hx : x.2 ∈ Ω)
    {w : W} (hw : I.IsInteriorPoint w) (hwx : place N (e w) = (x.1, x.2.1)) :
    tangentSpace (Total.toAmbient '' imageOver e Ω) x.toAmbient =
      (mfderiv I 𝓘(ℝ, Ambient N 1 0) (fun w => inAmbient N (e w)) w).toLinearMap.range := by
  have hO : IsOpen {y : Ambient N 1 0 | (y.2.1, ExtSimplex.vertex 0) ∈ Ω} :=
    hΩ.preimage ((continuous_fst.comp continuous_snd).prodMk continuous_const)
  have hxO : (x.toAmbient.2.1, ExtSimplex.vertex 0) ∈ Ω := by
    rwa [Subsingleton.elim (ExtSimplex.vertex 0) x.2.2]
  rw [image_imageOver, tangentSpace_inter_of_isOpen hO hxO, ← place_eq_iff.1 hwx,
    tangentSpace_range_of_isInteriorPoint h.contMDiff_inAmbient h.isClosedEmbedding_inAmbient
      h.injective_mfderiv_inAmbient hw]

/-- The vertical tangent vectors of the image at an interior point. -/
theorem mem_verticalSpace_iff (h : IsLift I θ e g) (hΩ : IsOpen Ω) {x : Total N 1 0} (hx : x.2 ∈ Ω)
    {w : W} (hw : I.IsInteriorPoint w) (hwx : place N (e w) = (x.1, x.2.1))
    {v : (Fin N → ℝ) × (Fin 1 → ℝ)} : v ∈ verticalSpace (imageOver e Ω) x ↔
      GMTW.ambient N ((place N).symm v) ∈ (θ (g w)).1 := by
  change ((v.1, v.2, 0) : Ambient N 1 0) ∈ tangentSpace _ _ ↔ _
  rw [h.tangentSpace_eq hΩ hx hw hwx, h.plane_eq]
  constructor
  · rintro ⟨u, hu⟩
    have h1 := (h.mfderiv_inAmbient w u).symm.trans hu
    have h2 : place N (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N) × ℝ) e w u) = v :=
      Prod.ext (congrArg (fun y => y.1) h1) (congrArg (fun y => y.2.1) h1)
    exact ⟨_, ⟨u, rfl⟩, congrArg _ ((place N).eq_symm_apply.2 h2)⟩
  · rintro ⟨_, ⟨u, rfl⟩, hu⟩
    have h2 := (place N).eq_symm_apply.1 (ambient_injective N hu)
    exact ⟨u, (h.mfderiv_inAmbient w u).trans (by subst h2; rfl)⟩

/-- The interior part of the image is a family. -/
theorem isFamily (h : IsLift I θ e g) (hΩ : IsOpen Ω)
    (hint : ∀ w, ((place N (e w)).2, ExtSimplex.vertex 0) ∈ Ω → I.IsInteriorPoint w) :
    IsFamily d Ω (imageOver e Ω) := by
  refine ⟨fun x hx => hx.1, fun K hKΩ hK => ?_, fun x hx => ?_⟩
  · let φ : W → Total N 1 0 := fun w =>
      ((place N (e w)).1, (place N (e w)).2, ExtSimplex.vertex 0)
    have hφ : Continuous φ := by
      have h1 := (place N).continuous.comp h.contMDiff.continuous
      exact (continuous_fst.comp h1).prodMk ((continuous_snd.comp h1).prodMk continuous_const)
    have h1 : IsCompact (φ ⁻¹' (Prod.snd ⁻¹' K)) := by
      refine (h.isProperMap.isCompact_preimage (hK.image ((continuous_apply 0).comp
        continuous_fst))).of_isClosed_subset ((hK.isClosed.preimage continuous_snd).preimage hφ)
        fun w hw => ⟨_, hw, place_snd (e w) 0⟩
    convert h1.image hφ using 1
    ext x
    constructor
    · rintro ⟨⟨-, w, hw⟩, hx⟩
      have h2 : φ w = x := Prod.ext (congrArg Prod.fst hw :) (Prod.ext (congrArg Prod.snd hw :)
        (Subsingleton.elim _ _))
      exact ⟨w, by rwa [mem_preimage, h2], h2⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨hKΩ hw, w, rfl⟩, hw⟩
  · obtain ⟨hxΩ, w, hwx⟩ := hx
    have hw : I.IsInteriorPoint w := hint w (by
      rwa [hwx, Subsingleton.elim (ExtSimplex.vertex 0) x.2.2])
    have hxM : x ∈ imageOver e Ω := ⟨hxΩ, w, hwx⟩
    refine (isSubmersiveOnAt_iff_map_tangentSpace (mem_image_of_mem _ hxM)).2 ⟨?_, ?_⟩
    · obtain ⟨c, F, hc, hF, hs, U, hU, hxU, hMU⟩ := exists_isLocalEquation_range_of_isInteriorPoint
        h.contMDiff_inAmbient h.isClosedEmbedding_inAmbient h.injective_mfderiv_inAmbient hw
      rw [place_eq_iff.1 hwx] at hs hxU
      have hdim : Module.finrank ℝ E₀ = d := by
        have h1 : Module.finrank ℝ (θ (g w)).1 = d := Module.finrank_eq_of_rank_eq (θ (g w)).2
        rw [h.plane_eq] at h1
        let P : Submodule ℝ (EuclideanSpace ℝ (Fin N) × ℝ) :=
          (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N) × ℝ) e w).toLinearMap.range
        exact (LinearMap.finrank_range_of_inj (h.injective_mfderiv w)).symm.trans
          ((Submodule.equivMapOfInjective _ (ambient_injective N) P).finrank_eq.trans h1)
      refine ⟨c, F, by rw [← hc, hdim, add_zero], hF, hs,
        U ∩ {y | (y.2.1, ExtSimplex.vertex 0) ∈ Ω}, hU.inter
          (hΩ.preimage ((continuous_fst.comp continuous_snd).prodMk continuous_const)),
        ⟨hxU, ((image_imageOver e Ω).subset (mem_image_of_mem _ hxM)).2⟩, ?_⟩
      rw [image_imageOver]
      ext y
      have h2 := Set.ext_iff.1 hMU y
      simp only [mem_inter_iff] at h2 ⊢
      tauto
    · rw [h.tangentSpace_eq hΩ hxΩ hw hwx]
      refine le_antisymm ?_ fun v hv => ?_
      · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
        have h1 : simplexProj N 1 0 (mfderiv I 𝓘(ℝ, Ambient N 1 0) (fun w => inAmbient N (e w)) w u)
          = 0 := congrArg (simplexProj N 1 0) (h.mfderiv_inAmbient w u)
        exact h1 ▸ Submodule.zero_mem _
      · have h1 : v = 0 := funext fun i => by
          simpa [simplexDirection, Subsingleton.elim (α := Fin 1) i 0] using hv
        exact h1 ▸ Submodule.zero_mem _

/-- **A strict lift gives a structured family** without parameters. -/
theorem isStructuredFamily (h : IsLift I θ e g) (hΩ : IsOpen Ω)
    (hint : ∀ w, ((place N (e w)).2, ExtSimplex.vertex 0) ∈ Ω → I.IsInteriorPoint w) :
    IsStructuredFamily (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d Ω
      (liftGraph θ (range fun w => (GMTW.ambient N (e w), g w)) ∩ {z | z.1.1.2 ∈ Ω}) := by
  choose pt hpt using fun x : imageOver e Ω => x.2.2
  have hptc : Continuous pt := by
    have h1 : pt = fun x => h.isClosedEmbedding_inAmbient.isEmbedding.toHomeomorph.symm
        ⟨x.1.toAmbient, pt x, place_eq_iff.1 (hpt x)⟩ := funext fun x =>
      ((Homeomorph.symm_apply_eq _).2 (Subtype.ext (place_eq_iff.1 (hpt x)).symm)).symm
    rw [h1]
    exact h.isClosedEmbedding_inAmbient.isEmbedding.toHomeomorph.symm.continuous.comp
      (Continuous.subtype_mk (Total.continuous_toAmbient.comp continuous_subtype_val) _)
  have hval : ∀ (x : imageOver e Ω) (v : (Fin N → ℝ) × (Fin 1 → ℝ)),
      v ∈ verticalSpace (imageOver e Ω) x.1 ↔
        GMTW.ambient N ((place N).symm v) ∈ (θ (g (pt x))).1 := fun x v =>
    h.mem_verticalSpace_iff hΩ x.2.1 (hint _ (by
      rw [hpt, Subsingleton.elim (ExtSimplex.vertex 0) x.1.2.2]
      exact x.2.1)) (hpt x)
  let f : verticalBundle (imageOver e Ω) →
      TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) := fun q =>
    ⟨g (pt ⟨q.1.1, q.2.1⟩), (⟨GMTW.ambient N ((place N).symm q.1.2),
      (hval ⟨q.1.1, q.2.1⟩ q.1.2).1 q.2.2⟩ : ↥(θ (g (pt ⟨q.1.1, q.2.1⟩))).1)⟩
  have hvec : ∀ q, ⇑(TangentialFibre.vec (f q).snd) = timeFirst (extendZero N q.1.2.1, q.1.2.2) :=
    fun q => (coe_ambient _).trans (by rw [ContinuousLinearEquiv.apply_symm_apply])
  refine .of_isFamily (f := f) (h.isFamily hΩ hint)
    ⟨continuous_induced_rng.2 (Continuous.prodMk ?_ ?_), fun x => ?_⟩ ?_
  · exact (g.continuous.comp hptc).comp
      (Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _)
  · exact (continuous_timeFirst.comp (((continuous_extendZero N).comp (continuous_fst.comp
      (continuous_snd.comp continuous_subtype_val))).prodMk (continuous_snd.comp
        (continuous_snd.comp continuous_subtype_val)))).congr fun q => (hvec q).symm
  · let L : verticalSpace (imageOver e Ω) x.1 →ₗ[ℝ] TangentialFibre θ (g (pt x)) :=
      ((GMTW.ambient N).comp (place N).symm.toLinearMap).restrict fun v hv => (hval x v).1 hv
    have hL : Bijective L := by
      refine ⟨fun v w h => Subtype.ext ((place N).symm.injective
        (ambient_injective N (congrArg TangentialFibre.vec h))), fun v => ?_⟩
      obtain ⟨v', -, hv⟩ := (h.plane_eq _).le (TangentialFibre.vec_mem v)
      have hv' : GMTW.ambient N ((place N).symm (place N v')) = TangentialFibre.vec v :=
        (congrArg (GMTW.ambient N) ((place N).symm_apply_apply v')).trans hv
      exact ⟨⟨place N v', (hval x _).2 (hv' ▸ TangentialFibre.vec_mem v)⟩,
        TangentialFibre.vec_injective hv'⟩
    exact ⟨g (pt x), LinearEquiv.ofBijective L hL, fun v => rfl⟩
  · ext z
    constructor
    · rintro ⟨q, rfl⟩
      refine ⟨⟨⟨_, ⟨pt ⟨q.1.1, q.2.1⟩, rfl⟩, ?_⟩, hvec q⟩, q.2.1.1⟩
      rw [coe_ambient, hpt]
      rfl
    · rintro ⟨⟨⟨p, ⟨w, hw⟩, hp⟩, hv⟩, hz⟩
      obtain ⟨rfl, hb⟩ : GMTW.ambient N (e w) = p ∧ g w = z.2.proj := Prod.mk.inj hw
      have h1 := timeFirst_injective ((coe_ambient (e w)).symm.trans hp)
      let x : imageOver e Ω :=
        ⟨((place N (e w)).1, z.1.1.2), hz, w, Prod.ext rfl (congrArg Prod.snd h1 :)⟩
      have hxw : pt x = w := h.injective ((place N).injective
        ((hpt x).trans (Prod.ext rfl (congrArg Prod.snd h1 :).symm)))
      have hmem : TangentialFibre.vec z.2.snd ∈ (θ (g (pt x))).1 := by
        rw [hxw, hb]
        exact TangentialFibre.vec_mem z.2.snd
      obtain ⟨v, -, hv'⟩ := (h.plane_eq _).le hmem
      have hv2 := timeFirst_injective ((coe_ambient v).symm.trans ((congrArg _ hv').trans hv))
      have hv3 : GMTW.ambient N ((place N).symm (place N v)) = TangentialFibre.vec z.2.snd :=
        (congrArg (GMTW.ambient N) ((place N).symm_apply_apply v)).trans hv'
      exact ⟨⟨(x, place N v), x.2, (hval x _).2 (hv3 ▸ hmem)⟩,
        Prod.ext (Prod.ext (Prod.ext (congrArg Prod.fst h1 :) rfl) hv2)
          (eq_of_vec_eq ((congrArg g hxw).trans hb) hv3)⟩

end IsLift

end CobordismProgram.StrictLift
