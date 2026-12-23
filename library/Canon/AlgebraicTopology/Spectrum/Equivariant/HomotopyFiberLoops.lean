import Canon.Lemmas.OrthogonalSpectrum.Hom

/-!
# The homotopy fiber of a morphism of orthogonal `G`-spectra, with its two morphisms

The homotopy fiber `F(f)` of a morphism `f : X ⟶ Y` of orthogonal `G`-spectra consists, at each
level, of the pairs of a path in `Y` from the base point and a point of `X` at whose image the
path ends. The loop spectrum `ΩY` of `Y` maps to it: a loop goes to the pair of itself and the
base point of `X`. It maps to `X`: a pair goes to its point.

## Main definitions

* `OrthogonalGSpectrum.homotopyFiberSpectrum f`: the homotopy fiber of `f`, an orthogonal
  `G`-spectrum.
* `OrthogonalGSpectrum.homotopyFiberProj f`: the morphism `p : F(f) ⟶ X`.
* `OrthogonalGSpectrum.loopSpectrum Y`: the loop spectrum of `Y`, with loops parametrised by the
  unit interval.
* `OrthogonalGSpectrum.homotopyFiberWithMaps f`: the homotopy fiber of `f` with the morphisms
  `i : ΩY ⟶ F(f)` and `p : F(f) ⟶ X`.
-/

open CategoryTheory

noncomputable section

namespace OrthogonalGSpectrum

/-- Two morphisms of orthogonal spectra with the same maps at all levels are equal. -/
theorem homotopyFiberHom_ext {X Y : OrthogonalSpectrum.{0}} {φ ψ : X ⟶ Y} (h : φ.f = ψ.f) :
    φ = ψ := by
  cases φ; cases ψ; cases h; rfl

/-- The pairs of the level `n` of the homotopy fiber of a morphism `f : X ⟶ Y` of orthogonal
spectra: the pairs `(l, x)` of a path `l` in `Y n`, parametrised by the unit interval, and a
point `x` of `X n` such that `l` starts at the base point and ends at `f x`. -/
def homotopyFiberSet {X Y : OrthogonalSpectrum.{0}} (f : X ⟶ Y) (n : ℕ) :
    Set (C(unitInterval, Y.X n) × X.X n) :=
  {p | p.1 0 = Y.base n ∧ p.1 1 = f.f n p.2}

section

variable {X Y : OrthogonalSpectrum.{0}} (f : X ⟶ Y)

/-- The constant path at the base point and the base point make up a pair of the homotopy
fiber. -/
theorem const_mem_homotopyFiberSet (n : ℕ) :
    (ContinuousMap.const unitInterval (Y.base n), X.base n) ∈ homotopyFiberSet f n :=
  ⟨rfl, (f.f_base n).symm⟩

/-- Let `φ` be a map between levels of `Y` that preserves the base points and `ψ` a map between
the same levels of `X` such that `φ ∘ f = f ∘ ψ`. A pair whose path is pointwise the image
under `φ` of the path of a pair of the homotopy fiber, and whose point is the image under `ψ` of
its point, is a pair of the homotopy fiber. -/
theorem mem_homotopyFiberSet_of_map {n k : ℕ} {p : C(unitInterval, Y.X n) × X.X n}
    (hp : p ∈ homotopyFiberSet f n) {φ : Y.X n → Y.X k} {ψ : X.X n → X.X k}
    (hφ : φ (Y.base n) = Y.base k) (hψ : ∀ x, φ (f.f n x) = f.f k (ψ x))
    {q : C(unitInterval, Y.X k) × X.X k} (hq : ∀ t, q.1 t = φ (p.1 t)) (hq' : q.2 = ψ p.2) :
    q ∈ homotopyFiberSet f k :=
  ⟨(hq 0).trans ((congrArg φ hp.1).trans hφ),
    (hq 1).trans (((congrArg φ hp.2).trans (hψ p.2)).trans (congrArg (f.f k) hq'.symm))⟩

end

/-- The homotopy fiber of a morphism `f : X ⟶ Y` of orthogonal spectra: the level `n` is the
space of the pairs `(l, x)` of a path `l` in `Y n`, parametrised by the unit interval, and a
point `x` of `X n` such that `l` starts at the base point and ends at `f x`. The base point is
the pair of the constant path and the base point of `X n`; the orthogonal group and the
structure maps act on the path pointwise and on the point as they do in `X`. -/
def homotopyFiberLevels {X Y : OrthogonalSpectrum.{0}} (f : X ⟶ Y) : OrthogonalSpectrum.{0} where
  X n := homotopyFiberSet f n
  base n := ⟨(.const unitInterval (Y.base n), X.base n), const_mem_homotopyFiberSet f n⟩
  act n A p := ⟨(⟨fun t => Y.act n A (p.1.1 t), (Y.continuous_act n).comp
      (continuous_const.prodMk p.1.1.continuous)⟩, X.act n A p.1.2),
    mem_homotopyFiberSet_of_map f p.2 (Y.act_base n A) (fun x => (f.f_act n A x).symm)
      (fun _ => rfl) rfl⟩
  σ n m k h p v := ⟨(⟨fun t => Y.σ n m k h (p.1.1 t) v, (Y.continuous_σ n m k h).comp
      (p.1.1.continuous.prodMk continuous_const)⟩, X.σ n m k h p.1.2 v),
    mem_homotopyFiberSet_of_map f p.2 (φ := fun y => Y.σ n m k h y v)
      (ψ := fun x => X.σ n m k h x v) (Y.σ_base n m k h v) (fun x => (f.f_σ n m k h x v).symm)
      (fun _ => rfl) rfl⟩
  act_one n p := Subtype.ext <| Prod.ext (ContinuousMap.ext fun _ => Y.act_one n _) (X.act_one n _)
  act_mul n A B p := Subtype.ext <| Prod.ext
    (ContinuousMap.ext fun _ => Y.act_mul n A B _) (X.act_mul n A B _)
  act_base n A := Subtype.ext <| Prod.ext
    (ContinuousMap.ext fun _ => Y.act_base n A) (X.act_base n A)
  continuous_act n := ((ContinuousMap.continuous_of_continuous_uncurry _ (by
      exact (Y.continuous_act n).comp (continuous_fst.fst.prodMk
        ((continuous_subtype_val.comp continuous_fst.snd).fst.eval continuous_snd)))).prodMk
      ((X.continuous_act n).comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd).snd))).subtype_mk _
  continuous_σ n m k h := ((ContinuousMap.continuous_of_continuous_uncurry _ (by
      exact (Y.continuous_σ n m k h).comp (((continuous_subtype_val.comp
        continuous_fst.fst).fst.eval continuous_snd).prodMk continuous_fst.snd))).prodMk
      ((X.continuous_σ n m k h).comp ((continuous_subtype_val.comp
        continuous_fst).snd.prodMk continuous_snd))).subtype_mk _
  σ_base n m k h v := Subtype.ext <| Prod.ext
    (ContinuousMap.ext fun _ => Y.σ_base n m k h v) (X.σ_base n m k h v)
  σ_infty n m k h p := Subtype.ext <| Prod.ext
    (ContinuousMap.ext fun _ => Y.σ_infty n m k h _) (X.σ_infty n m k h _)
  σ_zero n p := Subtype.ext <| Prod.ext (ContinuousMap.ext fun _ => Y.σ_zero n _) (X.σ_zero n _)
  σ_assoc n m q k l h₁ h₂ p a b := Subtype.ext <| Prod.ext
    (ContinuousMap.ext fun _ => Y.σ_assoc n m q k l h₁ h₂ _ a b)
    (X.σ_assoc n m q k l h₁ h₂ _ a b)
  σ_equivariant n m k h A B C hC p v := Subtype.ext <| Prod.ext
    (ContinuousMap.ext fun _ => Y.σ_equivariant n m k h A B C hC _ v)
    (X.σ_equivariant n m k h A B C hC _ v)

variable {G : Type} [Group G] [TopologicalSpace G]

/-- The action of an element `g` of `G` on the homotopy fiber of a morphism `f : X ⟶ Y` of
orthogonal `G`-spectra: it acts on the path pointwise and on the point as it does in `X`. -/
def homotopyFiberRho {X Y : OrthogonalGSpectrum.{0} G} (f : X ⟶ Y) (g : G) :
    homotopyFiberLevels f.hom.hom ⟶ homotopyFiberLevels f.hom.hom where
  f n p := ⟨(⟨fun t => (Y.obj.ρ g).f n (p.1.1 t),
      ((Y.obj.ρ g).continuous_f n).comp p.1.1.continuous⟩, (X.obj.ρ g).f n p.1.2),
    mem_homotopyFiberSet_of_map f.hom.hom p.2 ((Y.obj.ρ g).f_base n)
      (fun x => (congrArg (fun ψ : X.obj.V ⟶ Y.obj.V => ψ.f n x) (f.hom.comm g)).symm)
      (fun _ => rfl) rfl⟩
  continuous_f n := ((ContinuousMap.continuous_of_continuous_uncurry _ (by
      exact ((Y.obj.ρ g).continuous_f n).comp
        ((continuous_subtype_val.comp continuous_fst).fst.eval continuous_snd))).prodMk
      (((X.obj.ρ g).continuous_f n).comp (continuous_subtype_val.snd))).subtype_mk _
  f_base n := Subtype.ext <| Prod.ext
    (ContinuousMap.ext fun _ => (Y.obj.ρ g).f_base n) ((X.obj.ρ g).f_base n)
  f_act n A p := Subtype.ext <| Prod.ext
    (ContinuousMap.ext fun _ => (Y.obj.ρ g).f_act n A _) ((X.obj.ρ g).f_act n A _)
  f_σ n m k h p v := Subtype.ext <| Prod.ext
    (ContinuousMap.ext fun _ => (Y.obj.ρ g).f_σ n m k h _ v) ((X.obj.ρ g).f_σ n m k h _ v)

/-- The homotopy fiber `F(f)` of a morphism `f : X ⟶ Y` of orthogonal `G`-spectra: the level `n`
is the space of the pairs of a path in `Y n` from the base point and a point of `X n` at whose
image the path ends; the group `G`, the orthogonal group `O(n)` and the structure maps act on
the path pointwise and on the point as they do in `X`. -/
def homotopyFiberSpectrum {X Y : OrthogonalGSpectrum.{0} G} (f : X ⟶ Y) :
    OrthogonalGSpectrum.{0} G :=
  ⟨{ V := homotopyFiberLevels f.hom.hom
     ρ := { toFun := homotopyFiberRho f
            map_one' := homotopyFiberHom_ext (funext fun n => funext fun p => Subtype.ext <|
              Prod.ext (ContinuousMap.ext fun t => by
                change (Y.obj.ρ 1).f n (p.1.1 t) = p.1.1 t
                rw [map_one]; rfl) (by
                change (X.obj.ρ 1).f n p.1.2 = p.1.2
                rw [map_one]; rfl))
            map_mul' g h := homotopyFiberHom_ext (funext fun n => funext fun p => Subtype.ext <|
              Prod.ext (ContinuousMap.ext fun t => by
                change (Y.obj.ρ (g * h)).f n (p.1.1 t) = (Y.obj.ρ g).f n ((Y.obj.ρ h).f n (p.1.1 t))
                rw [map_mul]; rfl) (by
                change (X.obj.ρ (g * h)).f n p.1.2 = (X.obj.ρ g).f n ((X.obj.ρ h).f n p.1.2)
                rw [map_mul]; rfl)) } },
    fun n => ((ContinuousMap.continuous_of_continuous_uncurry _ (by
      exact (Y.property n).comp (continuous_fst.fst.prodMk
        ((continuous_subtype_val.comp continuous_fst.snd).fst.eval continuous_snd)))).prodMk
      ((X.property n).comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd).snd))).subtype_mk _⟩

/-- The morphism `p : F(f) ⟶ X` from the homotopy fiber of a morphism `f : X ⟶ Y` of orthogonal
`G`-spectra to `X`: at each level it sends the pair of a path in `Y n` and a point of `X n` to
the point. -/
def homotopyFiberProj {X Y : OrthogonalGSpectrum.{0} G} (f : X ⟶ Y) :
    homotopyFiberSpectrum f ⟶ X :=
  ObjectProperty.homMk
    { hom := ⟨fun _ p => p.1.2, fun _ => continuous_subtype_val.snd, fun _ => rfl,
        fun _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩
      comm := fun _ => rfl }

/-- The loops at the base point in the level `n` of an orthogonal spectrum `Y`: the paths in
`Y n`, parametrised by the unit interval, which start and end at the base point. -/
def loopSet (Y : OrthogonalSpectrum.{0}) (n : ℕ) : Set C(unitInterval, Y.X n) :=
  {ω | ω 0 = Y.base n ∧ ω 1 = Y.base n}

section

variable (Y : OrthogonalSpectrum.{0})

/-- A loop at the base point starts at the base point. -/
theorem apply_zero_of_mem_loopSet {n : ℕ} {ω : C(unitInterval, Y.X n)} (hω : ω ∈ loopSet Y n) :
    ω 0 = Y.base n :=
  hω.1

/-- A loop at the base point ends at the base point. -/
theorem apply_one_of_mem_loopSet {n : ℕ} {ω : C(unitInterval, Y.X n)} (hω : ω ∈ loopSet Y n) :
    ω 1 = Y.base n :=
  hω.2

/-- The constant path at the base point is a loop at the base point. -/
theorem const_mem_loopSet (n : ℕ) :
    ContinuousMap.const unitInterval (Y.base n) ∈ loopSet Y n :=
  ⟨rfl, rfl⟩

/-- A path which is pointwise the image of a loop at the base point under a map that preserves
the base points is a loop at the base point. -/
theorem mem_loopSet_of_map {n k : ℕ} {ω : C(unitInterval, Y.X n)} (hω : ω ∈ loopSet Y n)
    {φ : Y.X n → Y.X k} (hφ : φ (Y.base n) = Y.base k) {ω' : C(unitInterval, Y.X k)}
    (h : ∀ t, ω' t = φ (ω t)) : ω' ∈ loopSet Y k :=
  ⟨(h 0).trans ((congrArg φ hω.1).trans hφ), (h 1).trans ((congrArg φ hω.2).trans hφ)⟩

end

/-- The loop spectrum of an orthogonal spectrum `Y`: the level `n` is the space of the loops of
`Y n` at the base point, with the constant loop as base point; the orthogonal group and the
structure maps act on a loop pointwise. -/
def loopLevels (Y : OrthogonalSpectrum.{0}) : OrthogonalSpectrum.{0} where
  X n := loopSet Y n
  base n := ⟨.const unitInterval (Y.base n), const_mem_loopSet Y n⟩
  act n A ω := ⟨⟨fun t => Y.act n A (ω.1 t), (Y.continuous_act n).comp
      (continuous_const.prodMk ω.1.continuous)⟩,
    mem_loopSet_of_map Y ω.2 (Y.act_base n A) fun _ => rfl⟩
  σ n m k h ω v := ⟨⟨fun t => Y.σ n m k h (ω.1 t) v, (Y.continuous_σ n m k h).comp
      (ω.1.continuous.prodMk continuous_const)⟩,
    mem_loopSet_of_map Y ω.2 (φ := fun y => Y.σ n m k h y v) (Y.σ_base n m k h v) fun _ => rfl⟩
  act_one n ω := Subtype.ext (ContinuousMap.ext fun _ => Y.act_one n _)
  act_mul n A B ω := Subtype.ext (ContinuousMap.ext fun _ => Y.act_mul n A B _)
  act_base n A := Subtype.ext (ContinuousMap.ext fun _ => Y.act_base n A)
  continuous_act n := (ContinuousMap.continuous_of_continuous_uncurry _ (by
    exact (Y.continuous_act n).comp (continuous_fst.fst.prodMk
      ((continuous_subtype_val.comp continuous_fst.snd).eval continuous_snd)))).subtype_mk _
  continuous_σ n m k h := (ContinuousMap.continuous_of_continuous_uncurry _ (by
    exact (Y.continuous_σ n m k h).comp (((continuous_subtype_val.comp
      continuous_fst.fst).eval continuous_snd).prodMk continuous_fst.snd))).subtype_mk _
  σ_base n m k h v := Subtype.ext (ContinuousMap.ext fun _ => Y.σ_base n m k h v)
  σ_infty n m k h ω := Subtype.ext (ContinuousMap.ext fun _ => Y.σ_infty n m k h _)
  σ_zero n ω := Subtype.ext (ContinuousMap.ext fun _ => Y.σ_zero n _)
  σ_assoc n m q k l h₁ h₂ ω a b :=
    Subtype.ext (ContinuousMap.ext fun _ => Y.σ_assoc n m q k l h₁ h₂ _ a b)
  σ_equivariant n m k h A B C hC ω v :=
    Subtype.ext (ContinuousMap.ext fun _ => Y.σ_equivariant n m k h A B C hC _ v)

/-- The action of an element `g` of `G` on the loop spectrum of an orthogonal `G`-spectrum `Y`:
it acts on a loop pointwise. -/
def loopRho (Y : OrthogonalGSpectrum.{0} G) (g : G) :
    loopLevels Y.obj.V ⟶ loopLevels Y.obj.V where
  f n ω := ⟨⟨fun t => (Y.obj.ρ g).f n (ω.1 t),
      ((Y.obj.ρ g).continuous_f n).comp ω.1.continuous⟩,
    mem_loopSet_of_map Y.obj.V ω.2 ((Y.obj.ρ g).f_base n) fun _ => rfl⟩
  continuous_f n := (ContinuousMap.continuous_of_continuous_uncurry _ (by
    exact ((Y.obj.ρ g).continuous_f n).comp
      ((continuous_subtype_val.comp continuous_fst).eval continuous_snd))).subtype_mk _
  f_base n := Subtype.ext (ContinuousMap.ext fun _ => (Y.obj.ρ g).f_base n)
  f_act n A ω := Subtype.ext (ContinuousMap.ext fun _ => (Y.obj.ρ g).f_act n A _)
  f_σ n m k h ω v := Subtype.ext (ContinuousMap.ext fun _ => (Y.obj.ρ g).f_σ n m k h _ v)

/-- The loop spectrum `ΩY` of an orthogonal `G`-spectrum `Y`: the level `n` is the space of the
loops of `Y n` at the base point, parametrised by the unit interval; the group `G`, the
orthogonal group `O(n)` and the structure maps act on a loop pointwise. -/
def loopSpectrum (Y : OrthogonalGSpectrum.{0} G) : OrthogonalGSpectrum.{0} G :=
  ⟨{ V := loopLevels Y.obj.V
     ρ := { toFun := loopRho Y
            map_one' := hom_ext_of_f_eq (funext fun n => funext fun ω => Subtype.ext <|
              ContinuousMap.ext fun t => by
                change (Y.obj.ρ 1).f n (ω.1 t) = ω.1 t
                rw [map_one]
                rfl)
            map_mul' g h := hom_ext_of_f_eq (funext fun n => funext fun ω => Subtype.ext <|
              ContinuousMap.ext fun t => by
                change (Y.obj.ρ (g * h)).f n (ω.1 t) = (Y.obj.ρ g).f n ((Y.obj.ρ h).f n (ω.1 t))
                rw [map_mul]
                rfl) } },
    fun n => (ContinuousMap.continuous_of_continuous_uncurry _ (by
      exact (Y.property n).comp (continuous_fst.fst.prodMk
        ((continuous_subtype_val.comp continuous_fst.snd).eval continuous_snd)))).subtype_mk _⟩

/-- A loop of `Y n` at the base point and the base point of `X n` make up a pair of the homotopy
fiber of `f : X ⟶ Y`. -/
theorem loop_mem_homotopyFiberSet {X Y : OrthogonalSpectrum.{0}} (f : X ⟶ Y) {n : ℕ}
    {ω : C(unitInterval, Y.X n)} (hω : ω ∈ loopSet Y n) :
    (ω, X.base n) ∈ homotopyFiberSet f n :=
  ⟨apply_zero_of_mem_loopSet Y hω, (apply_one_of_mem_loopSet Y hω).trans (f.f_base n).symm⟩

/-- The morphism from the loop spectrum of `Y` to the homotopy fiber of `f : X ⟶ Y`: at each
level it sends a loop of `Y n` at the base point to the pair of this loop and the base point of
`X n`. -/
def loopSpectrumToHomotopyFiber {X Y : OrthogonalGSpectrum.{0} G} (f : X ⟶ Y) :
    loopSpectrum Y ⟶ homotopyFiberSpectrum f :=
  ObjectProperty.homMk
    { hom :=
        { f := fun n ω => ⟨(ω.1, X.obj.V.base n), loop_mem_homotopyFiberSet f.hom.hom ω.2⟩
          continuous_f := fun _ =>
            (continuous_subtype_val.prodMk continuous_const).subtype_mk _
          f_base := fun _ => rfl
          f_act := fun n A _ => Subtype.ext <| Prod.ext rfl (X.obj.V.act_base n A).symm
          f_σ := fun n m k h _ v => Subtype.ext <| Prod.ext rfl (X.obj.V.σ_base n m k h v).symm }
      comm := fun g => hom_ext_of_f_eq (funext fun n => funext fun _ =>
        Subtype.ext <| Prod.ext rfl ((X.obj.ρ g).f_base n).symm) }

/-- The **homotopy fiber** `F(f)` of a morphism `f : X ⟶ Y` of orthogonal `G`-spectra, with its
two morphisms **`i : ΩY ⟶ F(f)`** and **`p : F(f) ⟶ X`**: the triple `⟨F(f), i, p⟩`. The homotopy
fiber is the orthogonal `G`-spectrum `homotopyFiberSpectrum f` whose level `n` is the space of the
pairs of a path in `Y n` from the base point and a point of `X n` at whose image the path ends,
with the actions of `G` and of `O(n)` coming from those on `X n` and on `Y n`. At each level `i`
sends a loop of `Y n` at the base point to the pair of this loop and the base point of `X n`, and
`p` sends a pair to its point of `X n`.

See more: schwede-global-homotopy-theory p.263
See more: schwede-global-homotopy-theory p.264
See more: schwede-global-homotopy-theory p.264
Convention: a spectrum is its levels at `ℝⁿ` with `O(n)`-actions, which determine its values at all inner product spaces `V ≅ ℝ^(dim V)`; paths and loops are parametrised by the unit interval, the source's loops on `ℝ ∪ {∞}` composed with its map `t`; `G` is any group with a topology, compact Lie in the source. -/
def homotopyFiberWithMaps {X Y : OrthogonalGSpectrum.{0} G} (f : X ⟶ Y) :
    Σ F : OrthogonalGSpectrum.{0} G, (loopSpectrum Y ⟶ F) × (F ⟶ X) :=
  ⟨homotopyFiberSpectrum f, loopSpectrumToHomotopyFiber f, homotopyFiberProj f⟩

end OrthogonalGSpectrum
