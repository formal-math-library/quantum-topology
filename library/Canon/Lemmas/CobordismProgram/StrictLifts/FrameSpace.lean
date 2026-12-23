import Canon.Lemmas.CobordismProgram.StrictLifts.Deformation

/-!
# The space of isomorphisms of the planes of a tangential structure

A bundle map to `θ*γ_d` has at each point a linear isomorphism of a plane of `ℝ^∞` with the plane
`θ x` of a point `x`.  These isomorphisms form a space over `BO(d)`, whose points over the identity
isomorphisms are the points of `X`, and strict lifts through it are bundle maps to `θ*γ_d`.

## Main definitions

* `CobordismProgram.Topological.FrameSpace θ`, `CobordismProgram.Topological.frames θ`: the
  tangential structure whose strict lifts are the bundle maps to `θ*γ_d`.
* `CobordismProgram.Topological.toFrames θ`: the points of `X` with the identity isomorphism.

## Main results

* `CobordismProgram.Topological.continuous_frameOf`: continuous families of isomorphisms.
-/

open Bundle CobordismProgram.Theta FurtherTheorems.TangentialFibration TopCat

noncomputable section

namespace CobordismProgram.Topological

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, infiniteGrassmannian d))

/-- The points of `X` with a plane of `ℝ^∞` and a linear isomorphism onto it from the plane that
`θ` gives, recorded by the coordinates of the images of the projected unit vectors. -/
abbrev FrameSpace : Type :=
  {y : X × TopCat.infiniteGrassmannian d × (ℕ → ℕ → ℝ) //
    ∃ L : (θ y.1).1 ≃ₗ[ℝ] y.2.1.1, ∀ m, y.2.2 m =
      ⇑(L ⟨projColumn (θ y.1) m, (projColumn_spec _ m).1⟩ : ℕ →₀ ℝ)}

/-- The tangential structure of bundle maps to `θ*γ_d`: the plane of a point of `FrameSpace θ`. -/
def frames : C(FrameSpace θ, TopCat.infiniteGrassmannian d) :=
  ⟨fun y ↦ y.1.2.1, continuous_fst.comp (continuous_snd.comp continuous_subtype_val)⟩

/-- The isomorphism of planes of a point of the space of frames. -/
def frameEquiv (e : FrameSpace θ) : (θ e.1.1).1 ≃ₗ[ℝ] (frames θ e).1 :=
  e.2.choose

/-- The columns of a point of the space of frames. -/
theorem frameEquiv_projColumn (e : FrameSpace θ) (m : ℕ) :
    ⇑(frameEquiv θ e ⟨projColumn (θ e.1.1) m, (projColumn_spec _ m).1⟩ : ℕ →₀ ℝ) = e.1.2.2 m :=
  (e.2.choose_spec m).symm

/-- The frame of an isomorphism from the plane of a point. -/
def frameOf (x : X) (P V : infiniteGrassmannian d) (h : θ x = P) (f : P.1 ≃ₗ[ℝ] V.1) :
    FrameSpace θ :=
  ⟨(x, V, fun m ↦ ⇑(f ⟨projColumn P m, (projColumn_spec _ m).1⟩ : ℕ →₀ ℝ)), by
    subst h
    exact ⟨f, fun _ ↦ rfl⟩⟩

/-- The points of `X` with the identity isomorphism of their planes. -/
def toFrames : C(X, FrameSpace θ) where
  toFun x := frameOf θ x (θ x) (θ x) rfl (.refl ℝ _)
  continuous_toFun := Continuous.subtype_mk (continuous_id.prodMk (θ.continuous.prodMk
    (continuous_pi fun m ↦ continuous_pi fun n ↦
      (continuous_projColumn m n).comp θ.continuous))) _

/-- The isomorphism of the frame of an isomorphism. -/
theorem frameEquiv_frameOf (x : X) (V : infiniteGrassmannian d) (f : (θ x).1 ≃ₗ[ℝ] V.1) :
    frameEquiv θ (frameOf θ x (θ x) V rfl f) = f :=
  LinearEquiv.toLinearMap_injective (LinearMap.ext_on_range (span_projColumn_eq_top (θ x)) fun m ↦
    Subtype.ext (DFunLike.coe_injective
      (frameEquiv_projColumn θ (frameOf θ x (θ x) V rfl f) m)))

/-- The isomorphism of a point of `X` is the identity. -/
theorem frameEquiv_toFrames (x : X) : frameEquiv θ (toFrames θ x) = .refl ℝ _ :=
  frameEquiv_frameOf θ x (θ x) (.refl ℝ _)

/-- The coordinates of the image of a projected unit vector under the inverse isomorphism. -/
def inverseColumn (e : FrameSpace θ) (m : ℕ) : ℕ → ℝ :=
  ⇑((frameEquiv θ e).symm ⟨projColumn (frames θ e) m, (projColumn_spec _ m).1⟩ : ℕ →₀ ℝ)

/-- The columns of the inverse of the isomorphism of a frame. -/
theorem inverseColumn_frameOf (x : X) (P V : infiniteGrassmannian d) (h : θ x = P)
    (f : P.1 ≃ₗ[ℝ] V.1) (m : ℕ) : inverseColumn θ (frameOf θ x P V h f) m =
      ⇑(f.symm ⟨projColumn V m, (projColumn_spec _ m).1⟩ : ℕ →₀ ℝ) := by
  subst h
  exact congrArg (fun f : (θ x).1 ≃ₗ[ℝ] V.1 ↦
    ⇑(f.symm ⟨projColumn V m, (projColumn_spec _ m).1⟩ : ℕ →₀ ℝ)) (frameEquiv_frameOf θ x V f)

variable {θ}

/-- Frames with the same point, the same plane and the same inverse isomorphism agree. -/
theorem frame_eq_of_inverseColumn {e e' : FrameSpace θ} (hx : e.1.1 = e'.1.1)
    (hV : frames θ e = frames θ e') (h : inverseColumn θ e = inverseColumn θ e') : e = e' := by
  have hc := frameEquiv_projColumn θ e
  have hc' := frameEquiv_projColumn θ e'
  obtain ⟨⟨x, V, c⟩, he⟩ := e
  obtain ⟨⟨x', V', c'⟩, he'⟩ := e'
  obtain rfl : x = x' := hx
  obtain rfl : V = V' := hV
  have e : (frameEquiv θ ⟨(x, V, c), he⟩).symm = (frameEquiv θ ⟨(x, V, c'), he'⟩).symm :=
    LinearEquiv.toLinearMap_injective (LinearMap.ext_on_range (span_projColumn_eq_top V) fun m ↦
      Subtype.ext (DFunLike.coe_injective (congrFun h m)))
  refine Subtype.ext (Prod.ext rfl (Prod.ext rfl (funext fun m ↦ ?_)))
  rw [← hc, ← hc', ← LinearEquiv.symm_symm (frameEquiv θ ⟨(x, V, c), he⟩), e]
  rfl

/-- The images of the projected unit vectors under an isomorphism span its plane. -/
theorem span_range_projColumn {W V : infiniteGrassmannian d} (f : W.1 ≃ₗ[ℝ] V.1) :
    Submodule.span ℝ (Set.range fun m ↦
      (f ⟨projColumn W m, (projColumn_spec _ m).1⟩ : ℕ →₀ ℝ)) = V.1 := by
  change Submodule.span ℝ (Set.range ((V.1.subtype ∘ₗ f.toLinearMap) ∘ fun m ↦
    (⟨projColumn W m, _⟩ : W.1))) = _
  rw [Set.range_comp, ← Submodule.map_span, span_projColumn_eq_top, Submodule.map_top,
    LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]

variable {Y : Type*} [TopologicalSpace Y]

/-- Frames of isomorphisms with continuous inverse vary continuously. -/
theorem continuous_frameOf {x : Y → X} (hx : Continuous x) {P V : Y → infiniteGrassmannian d}
    (h : ∀ y, θ (x y) = P y) (hV : Continuous V) (f : ∀ y, (P y).1 ≃ₗ[ℝ] (V y).1)
    (hf : ∀ m n, Continuous fun y ↦
      ((f y).symm ⟨projColumn (V y) m, (projColumn_spec _ m).1⟩ : ℕ →₀ ℝ) n) :
    Continuous fun y ↦ frameOf θ (x y) (P y) (V y) (h y) (f y) := by
  have hP : Continuous P := (θ.continuous.comp hx).congr h
  refine Continuous.subtype_mk (hx.prodMk (hV.prodMk (continuous_pi fun m ↦ continuous_pi fun n ↦
    ?_))) _
  refine continuous_map_of_span (F := P) hf (fun y ↦ span_range_projColumn (f y).symm)
    (fun i y ↦ Subtype.prop _)
    (fun y ↦ Finsupp.lapply n ∘ₗ (V y).1.subtype ∘ₗ (f y).toLinearMap) (fun i ↦ ?_)
    (fun n ↦ (continuous_projColumn m n).comp hP) fun y ↦ (projColumn_spec _ m).1
  exact ((continuous_projColumn i n).comp hV).congr fun y ↦
    congrArg (fun w : (V y).1 ↦ (w : ℕ →₀ ℝ) n)
      ((f y).apply_symm_apply ⟨projColumn (V y) i, (projColumn_spec _ i).1⟩).symm

/-- The inverse isomorphisms of a continuous family of frames are continuous. -/
theorem continuous_framePoint {e : Y → FrameSpace θ} (he : Continuous e) {w : Y → ℕ →₀ ℝ}
    (hw : ∀ n, Continuous fun y ↦ w y n) (hwe : ∀ y, w y ∈ (frames θ (e y)).1) (n : ℕ) :
    Continuous fun y ↦ ((frameEquiv θ (e y)).symm ⟨w y, hwe y⟩ : ℕ →₀ ℝ) n := by
  refine continuous_map_of_span (F := fun y ↦ frames θ (e y)) (fun m n ↦ ?_)
    (fun y ↦ span_range_projColumn (frameEquiv θ (e y))) (fun i y ↦ Subtype.prop _)
    (fun y ↦ Finsupp.lapply n ∘ₗ (θ (e y).1.1).1.subtype ∘ₗ (frameEquiv θ (e y)).symm.toLinearMap)
    (fun i ↦ ?_) hw hwe
  · simp only [frameEquiv_projColumn]
    fun_prop
  · exact ((continuous_projColumn i n).comp (θ.continuous.comp
      (continuous_fst.comp (continuous_subtype_val.comp he)))).congr fun y ↦
        congrArg (fun w : (θ (e y).1.1).1 ↦ (w : ℕ →₀ ℝ) n) ((frameEquiv θ (e y)).symm_apply_apply
          ⟨projColumn (θ (e y).1.1) i, (projColumn_spec _ i).1⟩).symm

variable (θ) in
/-- The columns of the inverse isomorphisms are continuous. -/
theorem continuous_inverseColumn : Continuous (inverseColumn θ) :=
  continuous_pi fun m ↦ continuous_pi fun n ↦ continuous_framePoint continuous_id
    (fun n ↦ (continuous_projColumn m n).comp (frames θ).continuous) _ n

end CobordismProgram.Topological
