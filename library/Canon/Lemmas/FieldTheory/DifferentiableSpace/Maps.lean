/-
The smooth maps to a vector space with linear forms, as a sheaf of modules.
-/
import Canon.Lemmas.FieldTheory.DifferentiableSpace.Basic
import Canon.Lemmas.Manifold.BallChart

/-!
# Smooth maps to a vector space

A real vector space with a family of linear forms has smooth maps from every manifold, those that
are smooth under every form.  They are a sheaf of modules over the smooth functions.

## Main definitions

* `DifferentiableSpace.smoothMaps`: the sheaf of smooth maps.
* `DifferentiableSpace.value`, `DifferentiableSpace.component`: the value of a smooth map at a point
  and its composite with a form.
-/

open CategoryTheory Opposite
open scoped Manifold ContDiff

noncomputable section

namespace DifferentiableSpace

universe v

/-- A function on a manifold is smooth if it is so in all charts by a Euclidean space. -/
theorem contMDiff_of_charts {M : SmallSmoothManifoldCat} {t : M → ℝ}
    (ht : ∀ e : EuclideanSpace ℝ (Fin M.dim) → M, ContMDiff (𝓡 M.dim) (𝓡 M.dim) ∞ e →
      ContDiff ℝ ∞ (t ∘ e)) : ContMDiff (𝓡 M.dim) 𝓘(ℝ, ℝ) ∞ t := by
  intro p
  obtain ⟨e, he, -, rfl⟩ := Manifold.exists_ballChart (E := EuclideanSpace ℝ (Fin M.dim)) p
  have loc := he 0
  refine ((ht e he.contMDiff).contMDiff.contMDiffAt.comp (e 0)
    loc.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [loc.localInverse_open_source.mem_nhds loc.localInverse_mem_source] with y hy
  exact congrArg t (loc.localInverse_right_inv hy).symm

variable {ι : Type*} {E : Type v} [AddCommGroup E] [Module ℝ E] (l : ι → Module.Dual ℝ E)

/-- The maps from a manifold to `E` that are smooth under the linear forms. -/
def mapsGroup (M : SmallSmoothManifoldCat) : AddSubgroup (M → E) where
  carrier := {s | ∀ i, ContMDiff (𝓡 M.dim) 𝓘(ℝ, ℝ) ∞ fun p => l i (s p)}
  zero_mem' i := by simpa using contMDiff_const
  add_mem' {s t} hs ht i := ((hs i).add (ht i)).congr fun p => by simp
  neg_mem' {s} hs i := by simpa using (hs i).neg

instance (M : SmallSmoothManifoldCat) : Module (Functions M) (mapsGroup l M) where
  smul a s := ⟨fun p => a p • s.1 p, fun i => (a.contMDiff.mul (s.2 i)).congr fun p => by simp⟩
  one_smul s := Subtype.ext (funext fun p => one_smul ℝ (s.1 p))
  mul_smul a b s := Subtype.ext (funext fun p => mul_smul (a p) (b p) (s.1 p))
  smul_zero a := Subtype.ext (funext fun p => smul_zero (a p))
  smul_add a s t := Subtype.ext (funext fun p => smul_add (a p) (s.1 p) (t.1 p))
  add_smul a b s := Subtype.ext (funext fun p => add_smul (a p) (b p) (s.1 p))
  zero_smul s := Subtype.ext (funext fun p => zero_smul ℝ (s.1 p))

/-- The presheaf of these maps. -/
def mapsPresheaf : SmallSmoothManifoldCatᵒᵖ ⥤ AddCommGrpCat.{v} where
  obj M := AddCommGrpCat.of (mapsGroup l M.unop)
  map {M N} f := AddCommGrpCat.ofHom
    { toFun s := ⟨s.1 ∘ f.unop, fun i => (s.2 i).comp f.unop.contMDiff⟩
      map_zero' := rfl
      map_add' _ _ := rfl }

instance (M : SmallSmoothManifoldCatᵒᵖ) :
    Module (smoothFunctions.obj.obj M) ((mapsPresheaf l).obj M) :=
  inferInstanceAs (Module (Functions M.unop) (mapsGroup l M.unop))

/-- **The smooth maps to a vector space** with a family of linear forms: the maps from manifolds
that are smooth under every form, a sheaf of modules over the smooth functions. -/
def smoothMaps : SheafOfModules.{v} smoothFunctions where
  val := PresheafOfModules.ofPresheaf (mapsPresheaf l) fun _ _ _ _ _ => rfl
  isSheaf := by
    refine (Presheaf.isSheaf_iff_isSheaf_comp _ (mapsPresheaf l) (forget AddCommGrpCat)).2
      ((isSheaf_iff_isSheaf_of_type _ _).2 ?_)
    refine isSheaf_of_values _ (fun M (s : mapsGroup l M) => s.1)
      (fun M => (Subtype.val_injective : Function.Injective fun s : mapsGroup l M => s.1))
      (fun _ _ => rfl) fun M t ht => ⟨(⟨t, fun i => contMDiff_of_comp fun p => ?_⟩ : mapsGroup l M),
        rfl⟩
    obtain ⟨N, f, hf, hp, (s : mapsGroup l N), (hs : s.1 = _)⟩ := ht p
    exact ⟨N, f, hf, hp, (s.2 i).congr fun q => by rw [hs]; rfl⟩

variable {l} {M N : SmallSmoothManifoldCat}

/-- The smooth map given by its values. -/
def ofValue (s : M → E) (hs : ∀ i, ContMDiff (𝓡 M.dim) 𝓘(ℝ, ℝ) ∞ fun p => l i (s p)) :
    Sections (smoothMaps l) M :=
  (⟨s, hs⟩ : mapsGroup l M)

/-- The value of a smooth map at a point. -/
def value (s : Sections (smoothMaps l) M) (p : M) : E := (show mapsGroup l M from s).1 p

/-- The composite of a smooth map with one of the linear forms. -/
def component (i : ι) : Sections (smoothMaps l) M →ₗ[Functions M] Functions M where
  toFun s := ⟨fun p => l i (value s p), (show mapsGroup l M from s).2 i⟩
  map_add' s t := ContMDiffMap.ext fun p => map_add (l i) (value s p) (value t p)
  map_smul' a s := ContMDiffMap.ext fun p => map_smul (l i) (a p) (value s p)

@[simp]
theorem component_apply (i : ι) (s : Sections (smoothMaps l) M) (p : M) :
    component i s p = l i (value s p) := rfl

@[simp]
theorem value_ofValue (s : M → E) (hs) (p : M) : value (ofValue (l := l) s hs) p = s p := rfl

@[ext]
theorem value_ext {s t : Sections (smoothMaps l) M} (h : ∀ p, value s p = value t p) : s = t :=
  Subtype.ext (funext h : (show mapsGroup l M from s).1 = (show mapsGroup l M from t).1)

@[simp]
theorem value_add (s t : Sections (smoothMaps l) M) (p : M) :
    value (s + t) p = value s p + value t p := rfl

@[simp]
theorem value_smul (a : Functions M) (s : Sections (smoothMaps l) M) (p : M) :
    value (a • s) p = a p • value s p := rfl

@[simp]
theorem value_restrict (f : N ⟶ M) (s : Sections (smoothMaps l) M) (q : N) :
    value (restrict f s) q = value s (f q) := rfl

theorem component_restrict (f : N ⟶ M) (i : ι) (s : Sections (smoothMaps l) M) :
    component i (restrict f s) = pullback f (component i s) := rfl

end DifferentiableSpace
