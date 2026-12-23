import Canon.Lemmas.ComplementaryLemmas.TotTower.Spectrum
import Canon.Lemmas.StableHomotopy.Loop

/-!
# A cosimplicial spectrum of loops, paths and points

For a spectrum `Z` the loops, the paths that start at the base point, and the points form a complex
`ΩZ → PZ → Z`: a loop is a path, and a path has an end point. There is a cosimplicial spectrum with
this normalised complex. It has three levels that are not degenerate, and the middle one can be
contracted.
-/

universe u

open CategoryTheory SequentialSpectrum
open scoped Simplicial unitInterval

noncomputable section

namespace ComplementaryLemmas.PathComplex

/-- The conditions on a family of paths `p`, indexed by the maps `n ⟶ ⦋1⦌`, and a family of points
`q`, indexed by the maps `n ⟶ ⦋2⦌`: all paths start at the base point `w`, the path of the constant
map at `0` is constant, and the families agree along the faces. -/
structure IsCompatible {n : SimplexCategory} {W : Type*} [TopologicalSpace W] (w : W)
    (p : (n ⟶ ⦋1⦌) → C(I, W)) (q : (n ⟶ ⦋2⦌) → W) : Prop where
  /-- The paths start at the base point. -/
  start (g : n ⟶ ⦋1⦌) : p g 0 = w
  /-- The path of the constant map at `0` is constant. -/
  const (s : I) : p (SimplexCategory.const n ⦋1⦌ 0) s = w
  /-- The point on the face opposite to `0` is the end point of the path. -/
  face (g : n ⟶ ⦋1⦌) : q (g ≫ SimplexCategory.δ 0) = p g 1
  /-- The points on the other faces are the base point. -/
  other (g : n ⟶ ⦋1⦌) (i : Fin 2) : q (g ≫ SimplexCategory.δ i.succ) = w

/-- A based map sends compatible families to compatible families. -/
theorem IsCompatible.map {n : SimplexCategory} {W W' : Type*} [TopologicalSpace W]
    [TopologicalSpace W'] {w : W} {w' : W'} {p : (n ⟶ ⦋1⦌) → C(I, W)} {q : (n ⟶ ⦋2⦌) → W}
    (h : IsCompatible w p q) (f : C(W, W')) (hf : f w = w') :
    IsCompatible w' (fun g => f.comp (p g)) fun g => f (q g) where
  start g := (congrArg f (h.start g)).trans hf
  const s := (congrArg f (h.const s)).trans hf
  face g := congrArg f (h.face g)
  other g i := (congrArg f (h.other g i)).trans hf

/-- Compatible families can be pulled back along the operators of the simplex category. -/
theorem IsCompatible.comp {m n : SimplexCategory} {W : Type*} [TopologicalSpace W] {w : W}
    {p : (m ⟶ ⦋1⦌) → C(I, W)} {q : (m ⟶ ⦋2⦌) → W} (h : IsCompatible w p q) (θ : m ⟶ n) :
    IsCompatible w (fun g : n ⟶ ⦋1⦌ => p (θ ≫ g)) fun g => q (θ ≫ g) where
  start _ := h.start _
  const s := h.const s
  face _ := (congrArg q (Category.assoc _ _ _).symm).trans (h.face _)
  other _ i := (congrArg q (Category.assoc _ _ _).symm).trans (h.other _ i)

variable (Z : SequentialSpectrum.{u})

/-- The spectrum of compatible families of paths and points in a spectrum `Z`. -/
abbrev level (n : SimplexCategory) : SequentialSpectrum.{u} where
  space k := {y : ((n ⟶ ⦋1⦌) → C(I, Z.space k)) × ((n ⟶ ⦋2⦌) → Z.space k) //
    IsCompatible (Z.base k) y.1 y.2}
  base k := ⟨(fun _ => .const _ (Z.base k), fun _ => Z.base k),
    ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩⟩
  structMap k := ⟨fun x => ⟨(fun g => Z.pathSpectrum.structMap k (x.1, x.2.1.1 g),
      fun g => Z.structMap k (x.1, x.2.1.2 g)),
        x.2.2.map ((Z.structMap k).comp ⟨fun w => (x.1, w), by fun_prop⟩)
          (Z.structMap_base k x.1)⟩,
    Continuous.subtype_mk (.prodMk
      (continuous_pi fun g => (Z.pathSpectrum.structMap k).continuous.comp
        (continuous_fst.prodMk ((continuous_apply g).comp
          (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))))
      (continuous_pi fun g => (Z.structMap k).continuous.comp
        (continuous_fst.prodMk ((continuous_apply g).comp
          (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))))) _⟩
  structMap_zero k y := Subtype.ext (Prod.ext (funext fun g => Z.pathSpectrum.structMap_zero k _)
    (funext fun g => Z.structMap_zero k _))
  structMap_one k y := Subtype.ext (Prod.ext (funext fun g => Z.pathSpectrum.structMap_one k _)
    (funext fun g => Z.structMap_one k _))
  structMap_base k t := Subtype.ext (Prod.ext (funext fun g => Z.pathSpectrum.structMap_base k t)
    (funext fun g => Z.structMap_base k t))

variable {Z} in
/-- The paths of a family depend continuously on it. -/
theorem continuous_path {n : SimplexCategory} {k : ℕ} (g : n ⟶ ⦋1⦌) :
    Continuous fun y : (level Z n).space k => y.1.1 g :=
  (continuous_apply g).comp (continuous_fst.comp continuous_subtype_val)

variable {Z} in
/-- The points of a family depend continuously on it. -/
theorem continuous_point {n : SimplexCategory} {k : ℕ} (g : n ⟶ ⦋2⦌) :
    Continuous fun y : (level Z n).space k => y.1.2 g :=
  (continuous_apply g).comp (continuous_snd.comp continuous_subtype_val)

/-- The cosimplicial spectrum of loops, paths and points. -/
def object : CosimplicialObject SequentialSpectrum.{u} where
  obj := level Z
  map θ :=
    { app _ := ⟨fun y => ⟨(fun g => y.1.1 (θ ≫ g), fun g => y.1.2 (θ ≫ g)), y.2.comp θ⟩,
        Continuous.subtype_mk ((continuous_pi fun g => continuous_path (θ ≫ g)).prodMk
          (continuous_pi fun g => continuous_point (θ ≫ g))) _⟩
      app_base _ := rfl
      app_structMap _ _ _ := rfl }
  map_id _ := hom_ext fun _ y => Subtype.ext (Prod.ext
    (funext fun g => congrArg y.1.1 (Category.id_comp g))
    (funext fun g => congrArg y.1.2 (Category.id_comp g)))
  map_comp θ θ' := hom_ext fun _ y => Subtype.ext (Prod.ext
    (funext fun g => congrArg y.1.1 (Category.assoc θ θ' g))
    (funext fun g => congrArg y.1.2 (Category.assoc θ θ' g)))

end ComplementaryLemmas.PathComplex
