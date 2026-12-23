import Canon.Lemmas.ComplementaryLemmas.OperadOverL.OnPoints
import Canon.Lemmas.FoundationalLemmas.GeneratedSubspectrum

/-!
# The wedge of the powers of a spectrum over an operad

For an operad `C` over the linear isometries operad and a spectrum `X` the points `(c; x₁, …, xₙ)`,
for `c ∈ C(n)` and points `xᵢ` of `X`, generate the spectrum `⋁ C(n) ⋉ X^(n) / Σₙ`: maps out of it
are sequences of `Σₙ`-invariant maps `C(n) ⋉ X^(n) → Y`.

## Main definitions

* `ComplementaryLemmas.Wedge.wedge`: the spectrum.
* `ComplementaryLemmas.Wedge.unit`: the maps `C(n) ⋉ X^(n) → ⋁ C(n) ⋉ X^(n) / Σₙ`.
* `ComplementaryLemmas.Wedge.desc`: the map out of it given by a sequence of invariant maps.
-/

universe u

open CoordinateFree FoundationalLemmas
open CoordinateFree.IndexingSet (imageLevel)
open FoundationalLemmas.SphereLSpectrum (allLevels)

noncomputable section

namespace ComplementaryLemmas.Wedge

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] (C : OperadOverL.{u, u} U)
  (X : Spectrum.{u, u} (allLevels U))

/-- Sequences of maps `C(n) ⋉ X^(n) → Y`. -/
abbrev Families (Y : Prespectrum.{u, u} (allLevels U)) : Type u :=
  ∀ n, SmashFamily (C.aug n) (fun _ => X.obj) Y

variable {C X} in
/-- The maps are invariant under the symmetric groups. -/
def IsInvariant {Y : Prespectrum.{u, u} (allLevels U)}
    (θ : Families C X Y) : Prop :=
  ∀ {n : ℕ} (c : C.ops n) (σ : Equiv.Perm (Fin n))
    (V : Fin n → allLevels U) W h h' (x : ∀ i, X.obj.space (V i)),
      (θ n).map (C.act c σ) (fun i => V (σ i)) W h' (fun i => x (σ i)) = (θ n).map c V W h x

section OnPoints

variable {C X} {Y : Prespectrum.{u, u} (allLevels U)} {θ : Families C X Y} (hθ : IsInvariant θ)

include hθ

/-- `θ(cσ; x ∘ σ) = θ(c; x)`. -/
theorem onPoints_act {n : ℕ} (c : C.ops n) (σ : Equiv.Perm (Fin n)) (p : Fin n → LevelPoint X.obj) :
    (θ n).onPoints (C.act c σ) (fun i => p (σ i)) = (θ n).onPoints c p := by
  have h := LevelPoint.mapIsometry_perm σ (SmashFamily.aug_act_apply C c σ) fun i => (p i).1
  rw [SmashFamily.onPoints_eq _ _ _ (congrArg Subtype.val h).symm]
  exact congrArg (Sigma.mk _) (hθ c σ (fun i => (p i).1) _ rfl _ fun i => (p i).2)

/-- `θ(c'; x) = θ(c; x ∘ e)` for the operation `c'` that is `c` with its inputs renamed along
`e`. -/
theorem onPoints_relabel {m n : ℕ} (e : Fin m ≃ Fin n) (c : C.ops m)
    (p : Fin n → LevelPoint X.obj) : (θ n).onPoints (relabel C.toSigmaObjectOverL e c) p =
      (θ m).onPoints c fun i => p (e i) := by
  obtain rfl : m = n := Fin.equiv_iff_eq.1 ⟨e⟩
  rw [relabel_self]
  refine Eq.trans ?_ (onPoints_act hθ c e.symm fun i => p (e i))
  exact congrArg (SmashFamily.onPoints _ _) (funext fun i =>
    congrArg p (e.apply_symm_apply i).symm)

end OnPoints

/-- The points `(c; x₁, …, xₙ)`. -/
structure Generator where
  /-- The number of points. -/
  n : ℕ
  /-- The operation. -/
  op : C.ops n
  /-- The levels of the points. -/
  V : Fin n → allLevels U
  /-- The points. -/
  x : ∀ i, X.obj.space (V i)

variable {C X} in
/-- The level of the point `(c; x₁, …, xₙ)`. -/
abbrev Generator.level (g : Generator C X) : allLevels U :=
  imageLevel (C.aug g.n g.op) g.V

/-- The points of a level. -/
abbrev GeneratorAt (W : allLevels U) : Type u :=
  {g : Generator C X // W.1 = g.level.1}

/-- The families of points given by sequences of invariant maps. -/
def IsFamily (Y : Spectrum.{u, u} (allLevels U))
    (φ : ∀ W, GeneratorAt C X W → Y.obj.space W) : Prop :=
  ∃ θ : Families C X Y.obj, IsInvariant θ ∧
    ∀ W g, φ W g = (θ g.1.n).map g.1.op g.1.V W g.2 g.1.x

/-- The spectrum `⋁ C(n) ⋉ X^(n) / Σₙ`. -/
def wedge : Spectrum.{u, u} (allLevels U) :=
  GeneratedSubspectrum.generated (IsFamily C X)

/-- The maps `C(n) ⋉ X^(n) → ⋁ C(n) ⋉ X^(n) / Σₙ`. -/
def unit : Families C X (wedge C X).obj := fun n =>
  { map := fun c V W hW x => GeneratedSubspectrum.unit (IsFamily C X) W ⟨⟨n, c, V, x⟩, hW⟩
    map_base := fun c V W hW x i hx => Subtype.ext (funext fun k => by
      obtain ⟨θ, -, hθ⟩ := k.property
      exact (hθ W ⟨⟨n, c, V, x⟩, hW⟩).trans ((θ n).map_base c V W hW x i hx))
    map_structureMap := fun c V V' hV W W' hW hW' h x a b hb => Subtype.ext (funext fun k => by
      obtain ⟨θ, -, hθ⟩ := k.property
      exact (hθ W' ⟨⟨n, c, V', _⟩, hW'⟩).trans
        (((θ n).map_structureMap c V V' hV W W' hW hW' h x a b hb).trans
          (congrArg (fun y => k.spectrum.obj.structureMap W W' h (y, OnePoint.some b))
            (hθ W ⟨⟨n, c, V, x⟩, hW⟩).symm)))
    continuous_map := fun P _ _ _ c V W hW x => by
      refine continuous_induced_rng.2 (continuous_pi fun k : GeneratedSubspectrum.Pattern _ => ?_)
      obtain ⟨θ, -, hθ⟩ := k.property
      refine ((θ n).continuous_map P c V W hW x).congr fun q => ?_
      induction q using OnePoint.rec with
      | infty => rfl
      | coe p =>
        exact congrArg (fun y => k.spectrum.obj.structureMap
          (imageLevel (C.aug n (c p.1.1)) V) W (hW p.1.1)
            (y, OnePoint.some ⟨p.1.2, p.1.2.2, p.2⟩)) (hθ _ ⟨⟨n, c p.1.1, V, x p.1.1⟩, rfl⟩).symm }

theorem unit_isInvariant : IsInvariant (unit C X) := fun {n} c σ V W h h' x =>
  Subtype.ext (funext fun k => by
    obtain ⟨θ, hi, hθ⟩ := k.property
    exact (hθ W ⟨⟨n, _, _, _⟩, h'⟩).trans
      ((hi c σ V W h h' x).trans (hθ W ⟨⟨n, c, V, x⟩, h⟩).symm))

variable {C X} {Y : Spectrum.{u, u} (allLevels U)}

/-- The map out of `⋁ C(n) ⋉ X^(n) / Σₙ` given by a sequence of invariant maps. -/
def desc (θ : Families C X Y.obj) (hθ : IsInvariant θ) : wedge C X ⟶ Y :=
  GeneratedSubspectrum.descend (P := IsFamily C X)
    (fun W g => (θ g.1.n).map g.1.op g.1.V W g.2 g.1.x) ⟨θ, hθ, fun _ _ => rfl⟩

theorem desc_unit (θ : Families C X Y.obj) (hθ : IsInvariant θ) {n : ℕ} (c : C.ops n) V W h
    (x : ∀ i, X.obj.space (V i)) :
    (desc θ hθ).hom.map W ((unit C X n).map c V W h x) = (θ n).map c V W h x :=
  GeneratedSubspectrum.descend_unit (P := IsFamily C X)
    (fun W g => (θ g.1.n).map g.1.op g.1.V W g.2 g.1.x) ⟨θ, hθ, fun _ _ => rfl⟩ W ⟨⟨n, c, V, x⟩, h⟩

theorem hom_ext {f g : wedge C X ⟶ Y} (h : ∀ {n : ℕ} (c : C.ops n) V (x : ∀ i, X.obj.space (V i)),
    f.hom.map _ ((unit C X n).map c V _ rfl x) = g.hom.map _ ((unit C X n).map c V _ rfl x)) :
    f = g :=
  GeneratedSubspectrum.hom_ext _ fun W p => by
    obtain ⟨⟨n, c, V, x⟩, hW⟩ := p
    obtain rfl : W = imageLevel (C.aug n c) V := Subtype.ext hW
    exact h c V x

end ComplementaryLemmas.Wedge
