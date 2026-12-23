import Canon.AlgebraicTopology.Spectrum.Equivariant.CofiberSequence
import Canon.Lemmas.OrthogonalSpectrum.Hom

/-!
# The strict fiber of a morphism of orthogonal `G`-spectra

The strict fiber of a morphism `f : X ⟶ Y` of orthogonal `G`-spectra is the orthogonal
`G`-spectrum whose levels are the point-set fibers of the levels of `f` over the base points,
with the actions and the structure maps of `X`. It maps to the homotopy fiber of `f`, a point of
the fiber going to itself with the constant path at the base point.

## Main definitions

* `OrthogonalGSpectrum.strictFiber f`: the orthogonal `G`-spectrum of the fibers of `f`.
* `OrthogonalGSpectrum.strictFiberWithMap f`: the strict fiber of `f` with its morphism to the
  homotopy fiber of `f`.
-/

universe u

open CategoryTheory

namespace OrthogonalGSpectrum

variable {G : Type} [Group G] [TopologicalSpace G]

/-- The fiber of the level `n` of a morphism `f : X ⟶ Y` of orthogonal spectra over the base
point: the set of the points of `X n` which `f` sends to the base point of `Y n`. -/
def strictFiberSet {X Y : OrthogonalSpectrum.{u}} (f : X ⟶ Y) (n : ℕ) : Set (X.X n) :=
  {x | f.f n x = Y.base n}

section

variable {X Y : OrthogonalSpectrum.{u}} (f : X ⟶ Y)

/-- A morphism sends the points of its fiber over the base point to the base point. -/
theorem map_eq_base_of_mem_strictFiberSet {n : ℕ} {x : X.X n} (hx : x ∈ strictFiberSet f n) :
    f.f n x = Y.base n :=
  hx

/-- The base point lies in the fiber over the base point. -/
theorem base_mem_strictFiberSet (n : ℕ) : X.base n ∈ strictFiberSet f n :=
  f.f_base n

/-- The action of the orthogonal group preserves the fiber over the base point. -/
theorem act_mem_strictFiberSet {n : ℕ} (A : Matrix.orthogonalGroup (Fin n) ℝ) {x : X.X n}
    (hx : x ∈ strictFiberSet f n) : X.act n A x ∈ strictFiberSet f n :=
  (f.f_act n A x).trans ((congrArg (Y.act n A) hx).trans (Y.act_base n A))

/-- The structure maps preserve the fibers over the base points. -/
theorem σ_mem_strictFiberSet {n m k : ℕ} (h : n + m = k) {x : X.X n}
    (hx : x ∈ strictFiberSet f n) (v : OnePoint (Fin m → ℝ)) :
    X.σ n m k h x v ∈ strictFiberSet f k :=
  (f.f_σ n m k h x v).trans ((congrArg (fun y => Y.σ n m k h y v) hx).trans (Y.σ_base n m k h v))

end

/-- The strict fiber of a morphism `f : X ⟶ Y` of orthogonal spectra: the level `n` is the
subspace of the points of `X n` which `f` sends to the base point of `Y n`, with the base point,
the action of the orthogonal group and the structure maps of `X`. -/
def strictFiberLevels {X Y : OrthogonalSpectrum.{u}} (f : X ⟶ Y) : OrthogonalSpectrum.{u} where
  X n := strictFiberSet f n
  base n := ⟨X.base n, base_mem_strictFiberSet f n⟩
  act n A x := ⟨X.act n A x.1, act_mem_strictFiberSet f A x.2⟩
  σ n m k h x v := ⟨X.σ n m k h x.1 v, σ_mem_strictFiberSet f h x.2 v⟩
  act_one n x := Subtype.ext (X.act_one n x.1)
  act_mul n A B x := Subtype.ext (X.act_mul n A B x.1)
  act_base n A := Subtype.ext (X.act_base n A)
  continuous_act n := ((X.continuous_act n).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  continuous_σ n m k h := ((X.continuous_σ n m k h).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).subtype_mk _
  σ_base n m k h v := Subtype.ext (X.σ_base n m k h v)
  σ_infty n m k h x := Subtype.ext (X.σ_infty n m k h x.1)
  σ_zero n x := Subtype.ext (X.σ_zero n x.1)
  σ_assoc n m p k l h₁ h₂ x a b := Subtype.ext (X.σ_assoc n m p k l h₁ h₂ x.1 a b)
  σ_equivariant n m k h A B C hC x v := Subtype.ext (X.σ_equivariant n m k h A B C hC x.1 v)

/-- The action of `G` on the source of a morphism `f : X ⟶ Y` of orthogonal `G`-spectra
preserves the fibers of `f` over the base points. -/
theorem rho_mem_strictFiberSet {X Y : OrthogonalGSpectrum.{u} G} (f : X ⟶ Y) (g : G) {n : ℕ}
    {x : X.obj.V.X n} (hx : x ∈ strictFiberSet f.hom.hom n) :
    (X.obj.ρ g).f n x ∈ strictFiberSet f.hom.hom n :=
  (congrArg (fun ψ : X.obj.V ⟶ Y.obj.V => ψ.f n x) (f.hom.comm g)).trans
    ((congrArg ((Y.obj.ρ g).f n) hx).trans ((Y.obj.ρ g).f_base n))

/-- The action of an element `g` of `G` on the strict fiber of a morphism `f : X ⟶ Y` of
orthogonal `G`-spectra: the restriction of the action of `g` on `X`. -/
def strictFiberRho {X Y : OrthogonalGSpectrum.{u} G} (f : X ⟶ Y) (g : G) :
    strictFiberLevels f.hom.hom ⟶ strictFiberLevels f.hom.hom where
  f n x := ⟨(X.obj.ρ g).f n x.1, rho_mem_strictFiberSet f g x.2⟩
  continuous_f n := (((X.obj.ρ g).continuous_f n).comp continuous_subtype_val).subtype_mk _
  f_base n := Subtype.ext ((X.obj.ρ g).f_base n)
  f_act n A x := Subtype.ext ((X.obj.ρ g).f_act n A x.1)
  f_σ n m k h x v := Subtype.ext ((X.obj.ρ g).f_σ n m k h x.1 v)

/-- The orthogonal `G`-spectrum of the fibers of a morphism `f : X ⟶ Y` of orthogonal
`G`-spectra: its level `n` is the fiber `{x ∈ X n | f x = ∗}` of the level `n` of `f` over the
base point, a subspace of `X n` based at the base point of `X n`, with the restrictions of the
actions of `G` and of the orthogonal group `O(n)` on `X n` and of the structure maps of `X`. -/
def strictFiber {X Y : OrthogonalGSpectrum.{u} G} (f : X ⟶ Y) : OrthogonalGSpectrum.{u} G :=
  ⟨{ V := strictFiberLevels f.hom.hom
     ρ := { toFun := strictFiberRho f
            map_one' := by
              apply hom_ext_of_f_eq
              funext n x
              apply Subtype.ext
              change (X.obj.ρ 1).f n x.1 = x.1
              rw [map_one]
              rfl
            map_mul' g h := by
              apply hom_ext_of_f_eq
              funext n x
              apply Subtype.ext
              change (X.obj.ρ (g * h)).f n x.1 = (X.obj.ρ g).f n ((X.obj.ρ h).f n x.1)
              rw [map_mul]
              rfl } },
    fun n => ((X.property n).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩

/-- The morphism from the strict fiber of `f : X ⟶ Y` to the homotopy fiber of `f`: at each level
it sends a point `x` of the fiber to the pair of the constant path at the base point of `Y` and
the point `x`; the constant path ends at `f x` because `f x` is the base point. -/
def strictFiberComparison {X Y : OrthogonalGSpectrum.{0} G} (f : X ⟶ Y) :
    strictFiber f ⟶ homotopyFiberSpectrum f :=
  ObjectProperty.homMk
    { hom :=
        { f := fun n x =>
            ⟨(ContinuousMap.const unitInterval (Y.obj.V.base n), x.1), rfl,
              (map_eq_base_of_mem_strictFiberSet f.hom.hom x.2).symm⟩
          continuous_f := fun n =>
            (continuous_const.prodMk continuous_subtype_val).subtype_mk _
          f_base := fun n => rfl
          f_act := fun n A x => Subtype.ext <| Prod.ext
            (ContinuousMap.ext fun _ => (Y.obj.V.act_base n A).symm) rfl
          f_σ := fun n m k h x v => Subtype.ext <| Prod.ext
            (ContinuousMap.ext fun _ => (Y.obj.V.σ_base n m k h v).symm) rfl }
      comm := fun g => by
        apply hom_ext_of_f_eq
        funext n x
        exact Subtype.ext <| Prod.ext
          (ContinuousMap.ext fun _ => ((Y.obj.ρ g).f_base n).symm) rfl }

/-- The **strict fiber** of a morphism `f : X ⟶ Y` of orthogonal `G`-spectra, with its morphism
**`j`** to the homotopy fiber of `f`: the pair `⟨F, j⟩`. The strict fiber `F` is the orthogonal
`G`-spectrum `strictFiber f` whose levels are the fibers of the levels of `f` over the base
points, with the restrictions of the actions and of the structure maps of `X`. At each level `j`
sends a point `x` of the fiber to the pair of the constant path at the base point of `Y` and the
point `x`.

See more: schwede-global-homotopy-theory p.271
See more: schwede-global-homotopy-theory p.409
See more: schwede-global-homotopy-theory p.271
Convention: a spectrum is its levels at `ℝⁿ` with `O(n)`-actions, which determine its values at all inner product spaces `V ≅ ℝ^(dim V)`; a point of the homotopy fiber is a path in `Y` from the base point with a point of `X` at whose image it ends; `G` is any group with a topology, compact Lie in the source. -/
def strictFiberWithMap {X Y : OrthogonalGSpectrum.{0} G} (f : X ⟶ Y) :
    Σ F : OrthogonalGSpectrum.{0} G, F ⟶ homotopyFiberSpectrum f :=
  ⟨strictFiber f, strictFiberComparison f⟩

end OrthogonalGSpectrum
