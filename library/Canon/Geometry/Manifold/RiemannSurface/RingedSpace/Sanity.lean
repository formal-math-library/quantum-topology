import Canon.Geometry.Manifold.RiemannSurface.RingedSpace
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

open TopologicalSpace Topology

namespace SheafOfAlgebras

/-- The sheaf of all functions on `ℂ` (a specific sheaf of `ℂ`-algebras). -/
noncomputable def allFunctions : SheafOfAlgebras ℂ ℂ where
  sections _ := ⊤
  restrict_mem _ _ _ := Algebra.mem_top
  mem_of_locally _ _ := Algebra.mem_top

/-- `z ↦ ‖z‖`, viewed in `ℂ`, is not complex-differentiable at `0`. -/
theorem not_differentiableAt_ofReal_norm :
    ¬ DifferentiableAt ℂ (fun z : ℂ => ((‖z‖ : ℝ) : ℂ)) 0 := by
  intro h
  have h' := Complex.reCLM.differentiableAt.comp (0 : ℂ) (h.restrictScalars ℝ)
  exact not_differentiableAt_norm_zero (E := ℂ) (by simpa [Function.comp_def] using h')

/-- A function on an open `U ∋ 0` whose extension by zero is complex-differentiable on `U`
and that agrees with `g` on `U` makes `g` complex-differentiable at `0`. -/
theorem differentiableAt_of_differentiableOn_extend (U : Opens ℂ) (h0 : (0 : ℂ) ∈ U)
    (g : ℂ → ℂ) (f : U → ℂ) (hfg : ∀ x : U, f x = g x)
    (hf : DifferentiableOn ℂ (Function.extend Subtype.val f 0) U) : DifferentiableAt ℂ g 0 := by
  refine (hf.differentiableAt (U.isOpen.mem_nhds h0)).congr_of_eventuallyEq ?_
  filter_upwards [U.isOpen.mem_nhds h0] with y hy
  rw [← hfg ⟨y, hy⟩]
  exact (Subtype.val_injective.extend_apply f 0 ⟨y, hy⟩).symm

/-- The continuous map `z ↦ ‖z‖` of `ℂ` to itself. -/
noncomputable def normMap : C(ℂ, ℂ) :=
  ⟨fun z => ((‖z‖ : ℝ) : ℂ), Complex.continuous_ofReal.comp continuous_norm⟩

/-- The restriction to `U` of a function complex-differentiable on `ℂ` is a section of the
sheaf of holomorphic functions. -/
theorem mem_holomorphicFunctions_of_differentiable (U : Opens ℂ) (g : ℂ → ℂ)
    (hg : Differentiable ℂ g) : (fun z : U => g z) ∈ holomorphicFunctions.sections U :=
  show DifferentiableOn ℂ _ _ from hg.differentiableOn.congr fun x hx =>
    Subtype.val_injective.extend_apply (fun z : U => g z) 0 ⟨x, hx⟩

/-- On the two-point discrete space, the constant functions do not form a sheaf of `ℚ`-algebras:
the function `1` on one point and `0` on the other is locally constant but not constant.
Catalogue: nt-def-sheaf-of-algebras. -/
theorem not_exists_sections_eq_bot :
    ¬ ∃ O : SheafOfAlgebras ℚ Bool, ∀ U, O.sections U = ⊥ := by
  rintro ⟨O, hO⟩
  let f : (⊤ : Opens Bool) → ℚ := fun x => if x.1 then 1 else 0
  have hf : f ∈ O.sections ⊤ := by
    refine O.mem_of_locally f fun x => ⟨⟨{x.1}, isOpen_discrete _⟩, rfl, le_top, ?_⟩
    rw [hO, Algebra.mem_bot]
    refine ⟨f x, funext fun y => ?_⟩
    have hy : y.1 = x.1 := y.2
    simp only [Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, f, hy]
  rw [hO, Algebra.mem_bot] at hf
  obtain ⟨c, hc⟩ := hf
  have h1 := congrFun hc ⟨true, trivial⟩
  have h0 := congrFun hc ⟨false, trivial⟩
  simp only [Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, f] at h1 h0
  simp [h1] at h0

/-- Gluing over a cover by two opens: a function on `U₁ ∪ U₂` whose restrictions to `U₁` and `U₂`
are sections is a section.
Catalogue: nt-def-sheaf-of-algebras. -/
theorem mem_sections_sup {k X : Type*} [Field k] [TopologicalSpace X] (O : SheafOfAlgebras k X)
    {U₁ U₂ : Opens X} (f : ↥(U₁ ⊔ U₂) → k)
    (h₁ : (fun x : U₁ => f ⟨x, (le_sup_left : U₁ ≤ U₁ ⊔ U₂) x.2⟩) ∈ O.sections U₁)
    (h₂ : (fun x : U₂ => f ⟨x, (le_sup_right : U₂ ≤ U₁ ⊔ U₂) x.2⟩) ∈ O.sections U₂) :
    f ∈ O.sections (U₁ ⊔ U₂) := by
  refine O.mem_of_locally f fun x => ?_
  rcases Opens.mem_sup.mp x.2 with hx | hx
  · exact ⟨U₁, hx, le_sup_left, h₁⟩
  · exact ⟨U₂, hx, le_sup_right, h₂⟩

/-- The holomorphic functions on the open subsets of `ℂ` form a sheaf of `ℂ`-algebras.
Catalogue: nt-def-sheaf-of-algebras. -/
theorem exists_holomorphic : ∃ O : SheafOfAlgebras ℂ ℂ, ∀ (U : Opens ℂ) (f : U → ℂ),
    f ∈ O.sections U ↔ DifferentiableOn ℂ (Function.extend Subtype.val f 0) U :=
  ⟨holomorphicFunctions, fun _ _ => Iff.rfl⟩

/-- Over the empty open set every function, i.e. the single empty function, is a section.
Catalogue: nt-def-sheaf-of-algebras. -/
theorem mem_sections_bot {k X : Type*} [Field k] [TopologicalSpace X] (O : SheafOfAlgebras k X)
    (f : (⊥ : Opens X) → k) : f ∈ O.sections ⊥ := by
  have hf : f = algebraMap k _ 0 := funext fun x => x.2.elim
  rw [hf]
  exact (O.sections ⊥).algebraMap_mem 0

/-- For opens `W ⊆ Y ⊆ X`, a function on `W` is a section of `𝒪|Y` over `W` (seen as an open of
`Y`) exactly when it is a section of `𝒪` over `W`.
Catalogue: nt-def-restriction-sheaf. -/
theorem mem_restrict_comap_iff {k X : Type*} [Field k] [TopologicalSpace X]
    (O : SheafOfAlgebras k X) (Y W : Opens X) (hW : W ≤ Y) (f : W → k) :
    (fun y : Opens.comap ⟨Subtype.val, continuous_subtype_val⟩ W => f ⟨y.1.1, y.2⟩) ∈
      (O.restrict Y).sections (Opens.comap ⟨Subtype.val, continuous_subtype_val⟩ W) ↔
      f ∈ O.sections W := by
  constructor
  · intro h
    have h' : (fun x : ambientOpen Y (Opens.comap ⟨Subtype.val, continuous_subtype_val⟩ W) =>
        f ⟨x.1, Exists.snd x.2⟩) ∈ O.sections _ := h
    have hle : W ≤ ambientOpen Y (Opens.comap ⟨Subtype.val, continuous_subtype_val⟩ W) := by
      intro x hx
      exact ⟨hW hx, hx⟩
    have h'' := O.restrict_mem hle h'
    exact h''
  · intro h
    show (fun x : ambientOpen Y (Opens.comap ⟨Subtype.val, continuous_subtype_val⟩ W) =>
        f ⟨x.1, Exists.snd x.2⟩) ∈ O.sections _
    exact O.restrict_mem (fun x hx => Exists.snd hx) h

/-- The restriction of the sheaf of holomorphic functions to an open `Y ⊆ ℂ` does not contain the
continuous function `z ↦ ‖z‖` over `Y = ℂ`: restriction keeps the sections of the sheaf.
Catalogue: nt-def-restriction-sheaf. -/
theorem norm_not_mem_restrict_top :
    (fun z : (⊤ : Opens (⊤ : Opens ℂ)) => ((‖z.1.1‖ : ℝ) : ℂ)) ∉
      (holomorphicFunctions.restrict ⊤).sections ⊤ := by
  intro h
  have h' : DifferentiableOn ℂ (Function.extend Subtype.val
      (fun x : ambientOpen (⊤ : Opens ℂ) ⊤ => ((‖(x : ℂ)‖ : ℝ) : ℂ)) 0)
      (ambientOpen (⊤ : Opens ℂ) ⊤ : Set ℂ) := h
  exact not_differentiableAt_ofReal_norm <|
    differentiableAt_of_differentiableOn_extend _ (by simp) _ _ (fun _ => rfl) h'

/-- The identity map is a morphism of ringed spaces `(X, 𝒪) → (X, 𝒪)`.
Catalogue: nt-def-morphism-of-ringed-spaces. -/
theorem isHom_id {k X : Type*} [Field k] [TopologicalSpace X] (O : SheafOfAlgebras k X) :
    O.IsHom O (ContinuousMap.id X) :=
  fun _ _ hf => O.restrict_mem (fun _ hx => hx) hf

/-- The continuous map `z ↦ ‖z‖` of `ℂ` is not a morphism of ringed spaces
`(ℂ, 𝒪) → (ℂ, 𝒪)` for the sheaf `𝒪` of holomorphic functions: it pulls the coordinate back to a
non-holomorphic function.
Catalogue: nt-def-morphism-of-ringed-spaces. -/
theorem not_isHom_norm :
    ¬ holomorphicFunctions.IsHom holomorphicFunctions normMap := by
  intro h
  have h' := h (mem_holomorphicFunctions_of_differentiable ⊤ id differentiable_id)
  have h'' : DifferentiableOn ℂ (Function.extend Subtype.val
      (fun x : Opens.comap normMap ⊤ => ((‖(x : ℂ)‖ : ℝ) : ℂ)) 0) (Opens.comap normMap ⊤) := h'
  exact not_differentiableAt_ofReal_norm <|
    differentiableAt_of_differentiableOn_extend _ (by simp) _ _ (fun _ => rfl) h''

/-- Every ringed space `(X, 𝒪)` is isomorphic to itself, by the identity.
Catalogue: nt-def-isomorphism-of-ringed-spaces. -/
theorem nonempty_iso_self {k X : Type*} [Field k] [TopologicalSpace X]
    (O : SheafOfAlgebras k X) : Nonempty (O.Iso O) :=
  ⟨{ toHomeomorph := Homeomorph.refl X, isHom_toFun := isHom_id O, isHom_invFun := isHom_id O }⟩

/-- `ℂ` with all functions is not isomorphic to `ℂ` with the holomorphic functions, although the
identity is a homeomorphism that is a morphism in one direction.
Catalogue: nt-def-isomorphism-of-ringed-spaces. -/
theorem isEmpty_iso_allFunctions_holomorphicFunctions :
    IsEmpty (allFunctions.Iso holomorphicFunctions) := by
  refine ⟨fun e => ?_⟩
  have h := e.isHom_invFun (U' := ⊤) (f := fun x => ((‖e.toFun x.1‖ : ℝ) : ℂ)) Algebra.mem_top
  have h' : DifferentiableOn ℂ (Function.extend Subtype.val
      (fun x : Opens.comap ⟨e.invFun, e.continuous_invFun⟩ ⊤ =>
        ((‖e.toFun (e.invFun x.1)‖ : ℝ) : ℂ)) 0) (Opens.comap ⟨e.invFun, e.continuous_invFun⟩ ⊤) :=
    h
  exact not_differentiableAt_ofReal_norm <| differentiableAt_of_differentiableOn_extend _
    (by simp) _ _ (fun x => by
      show ((‖e.toFun (e.invFun x.1)‖ : ℝ) : ℂ) = _
      rw [e.right_inv x.1]) h'

/-- The coordinate function `z ↦ z` is a section of the standard ringed space `(V, 𝒪_V)` over every
open `U ⊆ V`.
Catalogue: nt-def-standard-ringed-space. -/
theorem coe_mem_standardRingedSpace (V : Opens ℂ) (U : Opens V) :
    (fun z : U => (z.1.1 : ℂ)) ∈ (standardRingedSpace V).sections U :=
  mem_holomorphicFunctions_of_differentiable (ambientOpen V U) id differentiable_id

/-- The continuous function `z ↦ ‖z‖` is not a section of the standard ringed space `(ℂ, 𝒪_ℂ)`.
Catalogue: nt-def-standard-ringed-space. -/
theorem norm_not_mem_standardRingedSpace :
    (fun z : (⊤ : Opens (⊤ : Opens ℂ)) => ((‖z.1.1‖ : ℝ) : ℂ)) ∉
      (standardRingedSpace ⊤).sections ⊤ := by
  intro h
  have h' : DifferentiableOn ℂ (Function.extend Subtype.val
      (fun x : ambientOpen (⊤ : Opens ℂ) ⊤ => ((‖(x : ℂ)‖ : ℝ) : ℂ)) 0)
      (ambientOpen (⊤ : Opens ℂ) ⊤ : Set ℂ) := h
  exact not_differentiableAt_ofReal_norm <|
    differentiableAt_of_differentiableOn_extend _ (by simp) _ _ (fun _ => rfl) h'

/-- The degenerate standard ringed space `V = ∅`: over the empty open its sections are all the
functions, i.e. the single empty function.
Catalogue: nt-def-standard-ringed-space. -/
theorem mem_standardRingedSpace_bot (f : (⊥ : Opens (⊥ : Opens ℂ)) → ℂ) :
    f ∈ (standardRingedSpace ⊥).sections ⊥ :=
  mem_sections_bot _ f

end SheafOfAlgebras

namespace SheafOfAlgebras

/-- The sheaf of holomorphic functions on the open subsets of `ℂ`, a sheaf of `ℂ`-algebras (Milne,
p. 16). -/
noncomputable def holomorphicModel : SheafOfAlgebras ℂ ℂ :=
  holomorphicFunctions

/-- An entire function `φ : ℂ → ℂ` is a morphism of ringed spaces `(ℂ, 𝒪) → (ℂ, 𝒪)` for
the sheaf `𝒪` of holomorphic functions: holomorphic `f` pulls back to the holomorphic `f ∘ φ`. -/
theorem isHom_holomorphicFunctions_of_differentiable (φ : C(ℂ, ℂ))
    (hφ : Differentiable ℂ φ) : holomorphicFunctions.IsHom holomorphicFunctions φ := by
  intro U f hf
  have hf' : DifferentiableOn ℂ (Function.extend Subtype.val f 0) U := hf
  show DifferentiableOn ℂ _ (Opens.comap φ U : Set ℂ)
  refine (hf'.comp hφ.differentiableOn fun x hx => hx).congr fun x hx => ?_
  exact (Subtype.val_injective.extend_apply (fun y : Opens.comap φ U => f ⟨φ y, y.2⟩) 0
    ⟨x, hx⟩).trans (Subtype.val_injective.extend_apply f 0 ⟨φ x, hx⟩).symm

/-- The squaring map `z ↦ z ^ 2` as a morphism of ringed spaces `(ℂ, 𝒪) → (ℂ, 𝒪)`, `𝒪` the sheaf
of holomorphic functions. -/
noncomputable def homSq : Hom holomorphicFunctions holomorphicFunctions where
  toFun z := z ^ 2
  continuous_toFun := continuous_pow 2
  isHom := isHom_holomorphicFunctions_of_differentiable ⟨fun z => z ^ 2, continuous_pow 2⟩
    (differentiable_pow 2)

/-- The translation `z ↦ z + 1` as an automorphism of the ringed space `(ℂ, 𝒪)`, `𝒪` the sheaf of
holomorphic functions. -/
noncomputable def isoAddOne : Iso holomorphicFunctions holomorphicFunctions where
  toHomeomorph := Homeomorph.addRight (1 : ℂ)
  isHom_toFun := isHom_holomorphicFunctions_of_differentiable _
    (differentiable_id.add_const (1 : ℂ))
  isHom_invFun := isHom_holomorphicFunctions_of_differentiable _
    (differentiable_id.sub_const (1 : ℂ))

end SheafOfAlgebras
