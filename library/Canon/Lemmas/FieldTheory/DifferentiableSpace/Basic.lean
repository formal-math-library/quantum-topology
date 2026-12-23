/-
Differentiable vector spaces: sheaves of modules over the smooth functions with a flat connection.
-/
import Canon.Geometry.Manifold.StructuredManifold.Site
import Mathlib.Algebra.Category.ModuleCat.Sheaf
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Differentiable vector spaces

A differentiable vector space, in the sense of Costello and Gwilliam, is a sheaf of modules over the
smooth functions on the site of smooth manifolds with a flat connection.  Its sections on a
manifold `M` are the smooth maps from `M` to it.

## Main definitions

* `DifferentiableSpace.smoothFunctions`: the sheaf of rings of smooth functions.
* `DifferentiableSpace.FlatConnection`: flat connections on a sheaf of modules over it.
* `DifferentiableSpace.SeriesAction`: smooth actions of the formal series.
-/

open CategoryTheory Opposite SmallSmoothManifoldCat SmallSmoothManifoldCat.Sanity
open scoped Manifold ContDiff

noncomputable section

namespace DifferentiableSpace

universe v

/-- The smooth real functions on a manifold. -/
abbrev Functions (M : SmallSmoothManifoldCat) : Type := C^∞⟮𝓡 M.dim, M; ℝ⟯

/-- Smooth functions are pulled back along smooth maps. -/
def pullback {N M : SmallSmoothManifoldCat} (f : N ⟶ M) : Functions M →+* Functions N where
  toFun a := ContMDiffMap.comp a f
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

section Values

variable {Y : Type*}

/-- **Presheaves of functions are sheaves** if their functions are those that belong to them along
the open embeddings of a cover. -/
theorem isSheaf_of_values (P : SmallSmoothManifoldCatᵒᵖ ⥤ Type v)
    (ev : ∀ M : SmallSmoothManifoldCat, P.obj (op M) → M → Y)
    (ev_injective : ∀ M, Function.Injective (ev M))
    (ev_map : ∀ {N M : SmallSmoothManifoldCat} (f : N ⟶ M) (a : P.obj (op M)),
      ev N (P.map f.op a) = ev M a ∘ f)
    (exists_ev : ∀ (M : SmallSmoothManifoldCat) (t : M → Y), (∀ p, ∃ (N : SmallSmoothManifoldCat)
      (f : N ⟶ M), Manifold.IsSmoothOpenEmbedding f ∧ p ∈ Set.range f ∧
        ∃ a, ev N a = t ∘ f) → ∃ a, ev M a = t) :
    Presieve.IsSheaf SmallSmoothManifoldCat.grothendieckTopology P := by
  intro M S hS x hx
  replace hx := (Presieve.compatible_iff_sieveCompatible x).1 hx
  replace hS := isLocallyOpen_of_mem hS
  have mem (p : M) : S (pt p) := by
    obtain ⟨N, f, hf, -, q, rfl⟩ := hS p
    exact pt_comp q f ▸ S.downward_closed hf (pt q)
  let t (p : M) : Y := ev point (x (pt p) (mem p)) default
  have key {N : SmallSmoothManifoldCat} (f : N ⟶ M) (hf : S f) : ev N (x f hf) = t ∘ f := by
    funext q
    have h := congrFun (ev_map (pt q) (x f hf)) default
    rw [← hx f (pt q) hf] at h
    exact h.symm
  obtain ⟨a, ha⟩ := exists_ev M t fun p => by
    obtain ⟨N, f, hf, h, hp⟩ := hS p
    exact ⟨N, f, h, hp, _, key f hf⟩
  refine ⟨a, fun N f hf => ev_injective _ (by rw [ev_map, ha, key]), fun b hb => ?_⟩
  refine ev_injective _ (funext fun p => ?_)
  have h := congrFun (ev_map (pt p) b) default
  rw [hb (pt p) (mem p), key] at h
  exact h.symm.trans (congrFun ha p).symm

end Values

/-- A function is smooth if it is so along open embeddings that reach all points. -/
theorem contMDiff_of_comp {M : SmallSmoothManifoldCat} {t : M → ℝ}
    (ht : ∀ p, ∃ (N : SmallSmoothManifoldCat) (f : N ⟶ M), Manifold.IsSmoothOpenEmbedding f ∧
      p ∈ Set.range f ∧ ContMDiff (𝓡 N.dim) 𝓘(ℝ, ℝ) ∞ (t ∘ f)) :
    ContMDiff (𝓡 M.dim) 𝓘(ℝ, ℝ) ∞ t := by
  intro p
  obtain ⟨N, f, hf, ⟨q, rfl⟩, h⟩ := ht p
  have loc := hf.2 q
  refine (h.contMDiffAt.comp (f q) loc.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [loc.localInverse_open_source.mem_nhds loc.localInverse_mem_source] with y hy
  exact congrArg t (loc.localInverse_right_inv hy).symm

/-- The presheaf of smooth functions. -/
def functionsPresheaf : SmallSmoothManifoldCatᵒᵖ ⥤ RingCat.{0} where
  obj M := RingCat.of (Functions M.unop)
  map f := RingCat.ofHom (pullback f.unop)

/-- **The sheaf of smooth functions** on the site of smooth manifolds. -/
def smoothFunctions : Sheaf SmallSmoothManifoldCat.grothendieckTopology RingCat.{0} where
  obj := functionsPresheaf
  property := by
    rw [Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget RingCat), isSheaf_iff_isSheaf_of_type]
    refine isSheaf_of_values _ (fun M (a : Functions M) => ⇑a)
      (fun M => (DFunLike.coe_injective : Function.Injective fun a : Functions M => ⇑a))
      (fun _ _ => rfl) fun M t ht => ⟨(⟨t, contMDiff_of_comp fun p => ?_⟩ : Functions M), rfl⟩
    obtain ⟨N, f, hf, hp, (a : Functions N), (ha : ⇑a = _)⟩ := ht p
    exact ⟨N, f, hf, hp, ha ▸ a.contMDiff⟩

variable (F : SheafOfModules.{v} smoothFunctions) {N M : SmallSmoothManifoldCat}

/-- The sections of a sheaf of modules over the smooth functions. -/
abbrev Sections (M : SmallSmoothManifoldCat) : Type v := F.val.obj (op M)

instance : Module (Functions M) (Sections F M) :=
  inferInstanceAs (Module (smoothFunctions.obj.obj (op M)) (F.val.obj (op M)))

variable {F} in
/-- Sections are pulled back along smooth maps. -/
def restrict (f : N ⟶ M) (s : Sections F M) : Sections F N := F.val.map f.op s

/-- A **flat connection** on a sheaf of modules over the smooth functions on smooth manifolds: the
covariant derivatives of sections along the vector fields of a manifold, which are the derivations
of its smooth functions.  With it the sheaf is a **differentiable vector space**.

See more: standard notion (Costello and Gwilliam, Factorization algebras in quantum field theory 1, Appendix B)
Convention: the connection, a map of sheaves from sections to one-forms with values in them, is given by its values on vector fields; that it commutes with pull-backs along `f` is the chain rule for the vector fields `X` with `df (X) = ∑ aᵢ (Yᵢ ∘ f)`. -/
structure FlatConnection where
  /-- The covariant derivative along a vector field. -/
  nabla (M : SmallSmoothManifoldCat) :
    Derivation ℝ (Functions M) (Functions M) →ₗ[Functions M] Sections F M →+ Sections F M
  /-- The Leibniz rule. -/
  nabla_smul : ∀ (M : SmallSmoothManifoldCat) (X : Derivation ℝ (Functions M) (Functions M))
    (a : Functions M) (s : Sections F M), nabla M X (a • s) = X a • s + a • nabla M X s
  /-- The curvature is zero. -/
  nabla_lie : ∀ (M : SmallSmoothManifoldCat) (X Y : Derivation ℝ (Functions M) (Functions M))
    (s : Sections F M), nabla M ⁅X, Y⁆ s = nabla M X (nabla M Y s) - nabla M Y (nabla M X s)
  /-- Covariant derivatives are natural in the manifold. -/
  nabla_restrict : ∀ {N M : SmallSmoothManifoldCat} (f : N ⟶ M)
    (X : Derivation ℝ (Functions N) (Functions N)) (k : ℕ) (a : Fin k → Functions N)
    (Y : Fin k → Derivation ℝ (Functions M) (Functions M)),
      (∀ h, X (pullback f h) = ∑ i, a i * pullback f (Y i h)) →
        ∀ s, nabla N X (restrict f s) = ∑ i, a i • restrict f (nabla M (Y i) s)

/-- A smooth action of the formal series `ℝ[[ħ]]` on a differentiable vector space, which makes it a
**differentiable `ℝ[[ħ]]`-module**: a bilinear map of differentiable vector spaces that is an
action.  The smooth maps from a manifold to `ℝ[[ħ]]` are the series of smooth functions, and they
act on the sections.

See more: standard notion (Costello and Gwilliam, Factorization algebras in quantum field theory 1, Appendix B) -/
structure SeriesAction {F : SheafOfModules.{v} smoothFunctions} (D : FlatConnection F) where
  /-- The action of series of smooth functions on sections. -/
  smul (M : SmallSmoothManifoldCat) : PowerSeries (Functions M) →+* AddMonoid.End (Sections F M)
  /-- A constant series acts as the function. -/
  smul_C : ∀ (M : SmallSmoothManifoldCat) (a : Functions M) (s : Sections F M),
    smul M (PowerSeries.C a) s = a • s
  /-- The action is natural in the manifold. -/
  smul_restrict : ∀ {N M : SmallSmoothManifoldCat} (f : N ⟶ M) (c : PowerSeries (Functions M))
    (s : Sections F M), smul N (c.map (pullback f)) (restrict f s) = restrict f (smul M c s)
  /-- The Leibniz rule for the action. -/
  nabla_smul : ∀ (M : SmallSmoothManifoldCat) (X : Derivation ℝ (Functions M) (Functions M))
    (c : PowerSeries (Functions M)) (s : Sections F M), D.nabla M X (smul M c s) =
      smul M (PowerSeries.mk fun n => X (PowerSeries.coeff n c)) s + smul M c (D.nabla M X s)

end DifferentiableSpace
