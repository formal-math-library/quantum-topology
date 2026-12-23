/-
Operads over the linear isometries operad, their algebras in spectra, and the free-algebra monad.
-/
import Canon.AlgebraicTopology.Operad.Assoc
import Canon.AlgebraicTopology.Spectrum.EInfinityRing.OperadAlgebra
import Canon.Lemmas.ComplementaryLemmas.OperadOverL.Continuity
import Mathlib.CategoryTheory.Monad.Algebra

/-!
# Operads over the linear isometries operad

An operad over the linear isometries operad `ℒ`, `ℒ(n)` the space of linear isometries `Uⁿ → U`,
acts on spectra over `U` by maps `C(n) ⋉ X^(n) → X`. The free-algebra monad of `C` sends a spectrum
to the free `C`-algebra on it.

The sources work with compactly generated spaces. Here spaces are arbitrary, and what the sources
ask to be continuous on a product is asked to be continuous along compact Hausdorff spaces over that
product, which for compactly generated spaces is the same.

## Main definitions

* `ComplementaryLemmas.SmashFamily`: maps of spectra `T ⋉ (X₁ ∧ ⋯ ∧ Xₙ) → Y`.
* `ComplementaryLemmas.OperadOverL`: operads over `ℒ`.
* `ComplementaryLemmas.OperadOverL.Action`: the structure of a `C`-algebra on a spectrum.
* `ComplementaryLemmas.OperadMonad`: the free-algebra monad of an operad over `ℒ`.
-/

universe u v w

open CategoryTheory CoordinateFree OnePoint
open CoordinateFree.IndexingSet (imageLevel)
open WithLp (toLp)

noncomputable section

namespace ComplementaryLemmas

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- A map of spectra `T ⋉ (X₁ ∧ ⋯ ∧ Xₙ) → Y` for a space `T` over `ℒ(n)`: for every `t` and all
subspaces `V₁, …, Vₙ` a map `X₁(V₁) × ⋯ × Xₙ(Vₙ) → Y(W)`, where `W` is the image of `V₁ ⊕ ⋯ ⊕ Vₙ`
under the isometry of `t`. These are the maps out of the twisted half-smash product, a spectrum with
a universal map of this kind (`ComplementaryLemmas.SmashFamily.exists_universal`).

See more: rezk-hopkins-miller-notes p.22
See more: rezk-hopkins-miller-notes p.27
Convention: spaces are arbitrary and the maps are continuous along compact Hausdorff spaces over `T` and the product of the levels; for the compactly generated spaces of the source this is continuity. -/
structure SmashFamily {T : Type w} [TopologicalSpace T] {n : ℕ}
    (ξ : C(T, LinearIsometrySpace (PiLp 2 fun _ : Fin n => U) U))
    (X : Fin n → Prespectrum.{u, v} (IndexingSet.univ : IndexingSet U))
    (Y : Prespectrum.{u, v} (IndexingSet.univ : IndexingSet U)) where
  /-- The map `X₁(V₁) × ⋯ × Xₙ(Vₙ) → Y(W)` of `t`. -/
  map : ∀ (t : T) (V : Fin n → (IndexingSet.univ : IndexingSet U))
    (W : (IndexingSet.univ : IndexingSet U)), W.1 = (imageLevel (ξ t) V).1 →
      (∀ i, (X i).space (V i)) → Y.space W
  /-- It is based in each variable. -/
  map_base : ∀ t V W hW x i, x i = (X i).base (V i) → map t V W hW x = Y.base W
  /-- It takes `(σ(x₁, a₁), …, σ(xₙ, aₙ))` to `σ(y, ξ_t(a₁, …, aₙ))`, `y` the value at `x`. -/
  map_structureMap : ∀ t (V V' : Fin n → (IndexingSet.univ : IndexingSet U))
    (hV : ∀ i, (V i).1 ≤ (V' i).1) (W W' : (IndexingSet.univ : IndexingSet U)) hW hW'
    (h : W.1 ≤ W'.1) (x : ∀ i, (X i).space (V i)) (a : ∀ i, ↥((V' i).1 ⊓ (V i).1ᗮ))
    (b : ↥(W'.1 ⊓ W.1ᗮ)), (b : U) = ξ t (toLp 2 fun i => (a i : U)) →
      map t V' W' hW' (fun i => (X i).structureMap _ _ (hV i) (x i, OnePoint.some (a i))) =
        Y.structureMap W W' h (map t V W hW x, OnePoint.some b)
  /-- Along a compact Hausdorff space `P` over `T` and over `X₁(V₁) × ⋯ × Xₙ(Vₙ)`, and for a subspace
  `W` that holds all images of `V₁ ⊕ ⋯ ⊕ Vₙ`, it is continuous on the Thom space over `P` of the
  complements of these images in `W`. -/
  continuous_map : ∀ (P : Type (max v w)) [TopologicalSpace P] [CompactSpace P] [T2Space P]
    (t : C(P, T)) (V : Fin n → (IndexingSet.univ : IndexingSet U))
    (W : (IndexingSet.univ : IndexingSet U)) (hW : ∀ p, (imageLevel (ξ (t p)) V).1 ≤ W.1)
    (x : C(P, ∀ i, (X i).space (V i))),
      Continuous fun q : OnePoint {p : P × W.1 //
          (p.2 : U) ∈ (imageLevel (ξ (t p.1)) V).1ᗮ} =>
        q.elim (Y.base W) fun p => Y.structureMap (imageLevel (ξ (t p.1.1)) V) W (hW p.1.1)
          (map (t p.1.1) V _ rfl (x p.1.1), OnePoint.some ⟨p.1.2, p.1.2.2, p.2⟩)

/-- The composite of a map `T ⋉ (X₁ ∧ ⋯ ∧ Xₙ) → Y` with maps of spectra `X'ᵢ → Xᵢ` and
`Y → Y'`. -/
def SmashFamily.conj {T : Type w} [TopologicalSpace T] {n : ℕ}
    {ξ : C(T, LinearIsometrySpace (PiLp 2 fun _ : Fin n => U) U)}
    {X X' : Fin n → Prespectrum.{u, v} (IndexingSet.univ : IndexingSet U)}
    {Y Y' : Prespectrum.{u, v} (IndexingSet.univ : IndexingSet U)} (θ : SmashFamily ξ X Y)
    (f : ∀ i, X' i ⟶ X i) (g : Y ⟶ Y') : SmashFamily ξ X' Y' where
  map t V W hW x := g.map W (θ.map t V W hW fun i => (f i).map (V i) (x i))
  map_base t V W hW x i hx := by
    rw [θ.map_base t V W hW _ i (by rw [hx, (f i).map_base]), g.map_base]
  map_structureMap t V V' hV W W' hW hW' h x a b hb := by
    simp only [(f _).map_structureMap]
    rw [θ.map_structureMap t V V' hV W W' hW hW' h _ a b hb, g.map_structureMap]
  continuous_map P _ _ _ t V W hW x := by
    refine ((g.map W).continuous.comp (θ.continuous_map P t V W hW
      ⟨fun p i => (f i).map (V i) (x p i), continuous_pi fun i =>
        ((f i).map (V i)).continuous.comp ((continuous_apply i).comp x.continuous)⟩)).congr ?_
    intro q
    induction q using OnePoint.rec with
    | infty => exact g.map_base W
    | coe p => exact g.map_structureMap _ _ _ _

/-- The operation `c ∈ C(m)` with its inputs renamed along a bijection `e`, so that it sends `x` to
`c(x ∘ e)`. The right action of a permutation `σ` renames along `σ⁻¹`. -/
def relabel (C : SigmaObjectOverL.{u, w} U) {m n : ℕ} (e : Fin m ≃ Fin n) (c : C.ops m) :
    C.ops n :=
  C.act (cast (congrArg C.ops (Fin.equiv_iff_eq.1 ⟨e⟩)) c)
    ((finCongr (Fin.equiv_iff_eq.1 ⟨e⟩)).symm.trans e).symm

theorem relabel_self (C : SigmaObjectOverL.{u, w} U) {n : ℕ} (e : Fin n ≃ Fin n) (c : C.ops n) :
    relabel C e c = C.act c e.symm :=
  rfl

theorem aug_relabel (C : SigmaObjectOverL.{u, w} U) {m n : ℕ} (e : Fin m ≃ Fin n) (c : C.ops m)
    (x : PiLp 2 fun _ : Fin n => U) :
    C.aug n (relabel C e c) x = C.aug m c (toLp 2 fun i => x (e i)) := by
  obtain rfl : m = n := Fin.equiv_iff_eq.1 ⟨e⟩
  rw [relabel_self, C.aug_act]
  rfl

variable (U) in
/-- An operad over the linear isometries operad `ℒ`: spaces `C(n)` with an action of the symmetric
groups from the right, a unit `1 ∈ C(1)` and a composition
`C(k) × C(j₁) × ⋯ × C(jₖ) → C(j₁ + ⋯ + jₖ)`, associative, unital and equivariant, with a map of
operads to `ℒ`. If the composition is continuous, this is an operad of spaces with a map of operads
to `ℒ`. For the compactly generated topology of the product the composition is always continuous
(`ComplementaryLemmas.OperadOverL.continuous_comp_compactlyGenerated`).

See more: rezk-hopkins-miller-notes p.27
See more: rezk-hopkins-miller-notes p.24
Convention: spaces are arbitrary and the composition is continuous along compact Hausdorff spaces
over the product; for the compactly generated spaces of the source this is continuity. -/
structure OperadOverL extends SigmaObjectOverL.{u, w} U where
  /-- The unit `1 ∈ C(1)`. -/
  one : ops 1
  /-- The composition `c(d₁, …, dₖ)`. -/
  comp : ∀ {k : ℕ} (js : Fin k → ℕ), ops k → (∀ i, ops (js i)) → ops (∑ i, js i)
  /-- The composition is continuous along compact Hausdorff spaces. -/
  continuous_comp : ∀ {k : ℕ} (js : Fin k → ℕ) (P : Type w) [TopologicalSpace P] [CompactSpace P]
    [T2Space P] (c : C(P, ops k)) (d : C(P, ∀ i, ops (js i))),
      Continuous fun p => comp js (c p) (d p)
  /-- The unit lies over the identity of `U`. -/
  aug_one : ∀ x, aug 1 one x = x 0
  /-- `c(d₁, …, dₖ)` lies over the composite of the isometry of `c` with the sum of those of the
  `dᵢ`. -/
  aug_comp : ∀ {k : ℕ} (js : Fin k → ℕ) (c : ops k) (d : ∀ i, ops (js i)) x,
    aug _ (comp js c d) x = aug k c (toLp 2 fun i =>
      aug (js i) (d i) (toLp 2 fun l => x (finSigmaFinEquiv ⟨i, l⟩)))
  /-- `1(c) = c`. -/
  one_comp : ∀ {j : ℕ} (c : ops j), comp (fun _ : Fin 1 => j) one (fun _ => c) =
    relabel toSigmaObjectOverL
      ((Equiv.uniqueSigma fun _ : Fin 1 => Fin j).symm.trans finSigmaFinEquiv) c
  /-- `c(1, …, 1) = c`. -/
  comp_one : ∀ {k : ℕ} (c : ops k), comp (fun _ => 1) c (fun _ => one) =
    relabel toSigmaObjectOverL
      ((Equiv.sigmaUnique (Fin k) fun _ => Fin 1).symm.trans finSigmaFinEquiv) c
  /-- `c(d₁, …, dₖ)(e₁₁, …) = c(d₁(e₁₁, …), …, dₖ(eₖ₁, …))`. -/
  comp_assoc : ∀ {k : ℕ} (js : Fin k → ℕ) (ls : Fin (∑ i, js i) → ℕ) (c : ops k)
      (d : ∀ i, ops (js i)) (e : ∀ m, ops (ls m)),
    comp ls (comp js c d) e = relabel toSigmaObjectOverL ((finSigmaFinEquiv (n := fun i =>
        ∑ l, ls (finSigmaFinEquiv ⟨i, l⟩))).symm.trans ((Equiv.sigmaCongrRight fun i =>
        (finSigmaFinEquiv (n := fun l => ls (finSigmaFinEquiv ⟨i, l⟩))).symm).trans
        ((Equiv.sigmaAssoc fun i l => Fin (ls (finSigmaFinEquiv ⟨i, l⟩))).symm.trans
        ((Equiv.sigmaCongrLeft (β := fun m => Fin (ls m)) finSigmaFinEquiv).trans
        finSigmaFinEquiv))))
      (comp (fun i => ∑ l, ls (finSigmaFinEquiv ⟨i, l⟩)) c fun i =>
        comp (fun l => ls (finSigmaFinEquiv ⟨i, l⟩)) (d i) fun l => e (finSigmaFinEquiv ⟨i, l⟩))
  /-- Renaming the inputs of `c` permutes the blocks of inputs of `c(d₁, …, dₖ)`. -/
  comp_relabel_left : ∀ {k k' : ℕ} (e : Fin k ≃ Fin k') (js : Fin k' → ℕ) (c : ops k)
      (d : ∀ i, ops (js i)),
    comp js (relabel toSigmaObjectOverL e c) d = relabel toSigmaObjectOverL
      (finSigmaFinEquiv.symm.trans
        ((Equiv.sigmaCongrLeft (β := fun i => Fin (js i)) e).trans finSigmaFinEquiv))
      (comp (fun i => js (e i)) c fun i => d (e i))
  /-- Renaming the inputs of each `dᵢ` does so in the `i`-th block of inputs of `c(d₁, …, dₖ)`. -/
  comp_relabel_right : ∀ {k : ℕ} (js js' : Fin k → ℕ) (τ : ∀ i, Fin (js i) ≃ Fin (js' i))
      (c : ops k) (d : ∀ i, ops (js i)),
    comp js' c (fun i => relabel toSigmaObjectOverL (τ i) (d i)) = relabel toSigmaObjectOverL
      (finSigmaFinEquiv.symm.trans ((Equiv.sigmaCongrRight τ).trans finSigmaFinEquiv))
      (comp js c d)

namespace OperadOverL

section LinearIsometries

/-- Linear isometries with the same values are equal. -/
theorem isometry_ext {E F : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {f g : LinearIsometrySpace E F}
    (h : ∀ x, f x = g x) : f = g := by
  obtain ⟨f⟩ := f
  obtain ⟨g⟩ := g
  exact congrArg LinearIsometrySpace.mk (LinearIsometry.ext h)

variable (U) in
/-- The spaces `ℒ(n)` with the action of the symmetric groups on the summands of `Uⁿ`. -/
def isometriesObject : SigmaObjectOverL.{u, u} U where
  ops n := LinearIsometrySpace (PiLp 2 fun _ : Fin n => U) U
  act f σ := f.permRight σ
  act_one _ := isometry_ext fun _ => rfl
  act_mul _ _ _ := isometry_ext fun _ => rfl
  continuous_act {n} σ := by
    let g := LinearIsometrySpace.toContinuousMap (⟨(LinearIsometryEquiv.piLpCongrLeft 2 ℝ U
      σ).toLinearIsometry⟩ : LinearIsometrySpace (PiLp 2 fun _ : Fin n => U) _)
    let _ := colimitTopology U
    let _ := colimitTopology (PiLp 2 fun _ : Fin n => U)
    exact continuous_induced_rng.2 ((ContinuousMap.continuous_precomp g).comp
      (continuous_induced_dom (f := LinearIsometrySpace.toContinuousMap)))
  aug _ := ContinuousMap.id _
  aug_act _ _ := rfl

end LinearIsometries

section Product

variable (C : OperadOverL.{u, w} U) (D : Operad.{0})

/-- The spaces `C(n) × D(n)`, over `ℒ(n)` by the first factor. -/
def prodObject : SigmaObjectOverL.{u, w} U where
  ops n := C.ops n × D.ops n
  act c σ := (C.act c.1 σ, D.relabel σ.symm c.2)
  act_one c := Prod.ext (C.act_one c.1) (D.relabel_refl c.2)
  act_mul c σ τ := Prod.ext (C.act_mul c.1 σ τ) (D.relabel_trans σ.symm τ.symm c.2)
  continuous_act σ := ((C.continuous_act σ).comp continuous_fst).prodMk
    ((D.continuous_relabel _).comp continuous_snd)
  aug n := (C.aug n).comp .fst
  aug_act c σ := C.aug_act c.1 σ

theorem relabel_prod {m n : ℕ} (e : Fin m ≃ Fin n) (c : C.ops m × D.ops m) :
    relabel (C.prodObject D) e c = (relabel C.toSigmaObjectOverL e c.1, D.relabel e c.2) := by
  obtain rfl : m = n := Fin.equiv_iff_eq.1 ⟨e⟩
  rfl

/-- The product `C × D` of an operad over `ℒ` with an operad, as an operad over `ℒ`. -/
def prod : OperadOverL.{u, w} U where
  toSigmaObjectOverL := C.prodObject D
  one := (C.one, D.one)
  comp js c d := (C.comp js c.1 fun i => (d i).1, D.comp js c.2 fun i => (d i).2)
  continuous_comp js P _ _ _ c d :=
    (C.continuous_comp js P ⟨fun p => (c p).1, continuous_fst.comp c.continuous⟩
      ⟨fun p i => (d p i).1, continuous_pi fun i =>
        continuous_fst.comp ((continuous_apply i).comp d.continuous)⟩).prodMk
      ((D.continuous_comp js).comp ((continuous_snd.comp c.continuous).prodMk
        (continuous_pi fun i => continuous_snd.comp ((continuous_apply i).comp d.continuous))))
  aug_one := C.aug_one
  aug_comp js c d := C.aug_comp js c.1 fun i => (d i).1
  one_comp c := (Prod.ext (C.one_comp c.1) (D.one_comp c.2)).trans (relabel_prod C D _ _).symm
  comp_one c := (Prod.ext (C.comp_one c.1) (D.comp_one c.2)).trans (relabel_prod C D _ _).symm
  comp_assoc js ls c d e := (Prod.ext (C.comp_assoc js ls c.1 (fun i => (d i).1) fun m => (e m).1)
    (D.comp_assoc js ls c.2 (fun i => (d i).2) fun m => (e m).2)).trans (relabel_prod C D _ _).symm
  comp_relabel_left e js c d := by
    refine (congrArg (fun c : C.ops _ × D.ops _ => (C.comp js c.1 fun i => (d i).1,
      D.comp js c.2 fun i => (d i).2)) (relabel_prod C D e c)).trans ?_
    exact (Prod.ext (C.comp_relabel_left e js c.1 fun i => (d i).1)
      (D.comp_relabel_left e js c.2 fun i => (d i).2)).trans (relabel_prod C D _ _).symm
  comp_relabel_right js js' τ c d := by
    refine (congrArg (fun d : ∀ i, C.ops (js' i) × D.ops (js' i) => (C.comp js' c.1 fun i =>
      (d i).1, D.comp js' c.2 fun i => (d i).2)) (funext fun i =>
        relabel_prod C D (τ i) (d i))).trans ?_
    exact (Prod.ext (C.comp_relabel_right js js' τ c.1 fun i => (d i).1)
      (D.comp_relabel_right js js' τ c.2 fun i => (d i).2)).trans (relabel_prod C D _ _).symm

end Product

/-- The structure of a `C`-algebra on a spectrum `X`: maps of spectra `θₙ : C(n) ⋉ X^(n) → X` that
respect the actions of the symmetric groups, the unit and the composition of `C`; in other words a
map from `C` to the operad of operations on `X`, over `ℒ`. The `C`-algebras are the algebras over
the free-algebra monad of `C`.

See more: rezk-hopkins-miller-notes p.27
Convention: spaces are arbitrary and `θₙ` is continuous along compact Hausdorff spaces over its
source; for the compactly generated spaces of the source this is continuity. -/
structure Action (C : OperadOverL.{u, w} U)
    (X : Spectrum.{u, v} (IndexingSet.univ : IndexingSet U)) where
  /-- The map `θₙ : C(n) ⋉ X^(n) → X`. -/
  family : ∀ n, SmashFamily (C.aug n) (fun _ => X.obj) X.obj
  /-- `θ(c σ; x ∘ σ) = θ(c; x)`. -/
  map_act : ∀ {n : ℕ} (c : C.ops n) (σ : Equiv.Perm (Fin n))
    (V : Fin n → (IndexingSet.univ : IndexingSet U)) W hW hW' (x : ∀ i, X.obj.space (V i)),
      (family n).map (C.act c σ) (fun i => V (σ i)) W hW' (fun i => x (σ i)) =
        (family n).map c V W hW x
  /-- `θ(1; x) = x`. -/
  map_one : ∀ (V : (IndexingSet.univ : IndexingSet U)) hV (x : X.obj.space V),
    (family 1).map C.one (fun _ => V) V hV (fun _ => x) = x
  /-- `θ(c(d₁, …, dₖ); x) = θ(c; θ(d₁; x₁), …, θ(dₖ; xₖ))`, `xᵢ` the `i`-th block of `x`. -/
  map_comp : ∀ {k : ℕ} (js : Fin k → ℕ) (c : C.ops k) (d : ∀ i, C.ops (js i))
    (V : Fin (∑ i, js i) → (IndexingSet.univ : IndexingSet U))
    (V' : Fin k → (IndexingSet.univ : IndexingSet U)) W
    (hV : ∀ i, (V' i).1 =
      (imageLevel (C.aug (js i) (d i)) fun l => V (finSigmaFinEquiv ⟨i, l⟩)).1) hW hW'
    (x : ∀ m, X.obj.space (V m)),
      (family _).map (C.comp js c d) V W hW' x = (family k).map c V' W hW fun i =>
        (family (js i)).map (d i) (fun l => V (finSigmaFinEquiv ⟨i, l⟩)) (V' i) (hV i)
          fun l => x (finSigmaFinEquiv ⟨i, l⟩)

/-- A map of spectra between `C`-algebras is a map of `C`-algebras if it respects the operations,
`f(θ(c; x)) = θ(c; f ∘ x)`. -/
def IsHom {C : OperadOverL.{u, w} U} {X Y : Spectrum.{u, v} (IndexingSet.univ : IndexingSet U)}
    (a : C.Action X) (b : C.Action Y) (f : X ⟶ Y) : Prop :=
  ∀ {n : ℕ} (c : C.ops n) V W hW x, f.hom.map W ((a.family n).map c V W hW x) =
    (b.family n).map c V W hW fun i => f.hom.map (V i) (x i)

end OperadOverL

/-- The free-algebra monad of an operad `C` over `ℒ`: a monad `T` on spectra with the structure of a
`C`-algebra on every `TX`, such that `TX` is the free `C`-algebra on `X`, with `X → TX` the unit of
the monad, and the product `TTX → TX` is a map of `C`-algebras. For a spectrum `X` of compactly
generated spaces `TX` is the wedge `⋁ C(n) ⋉ X^(n) / Σₙ` of the source
(`ComplementaryLemmas.OperadMonad.existsUnique_wedge`), and the monad is unique up to isomorphism
(`ComplementaryLemmas.OperadMonad.nonempty_iso`).

See more: rezk-hopkins-miller-notes p.27
See more: rezk-hopkins-miller-notes p.28
Convention: `TX` is given by its universal property and not by the formula
`TX = ⋁ C(n) ⋉ X^(n) / Σₙ` of the source, whose spaces are compactly generated; for
arbitrary spaces, as here, `X → TX` need not be continuous for the formula. -/
structure OperadMonad (C : OperadOverL.{u, w} U) where
  /-- The monad `T`. -/
  toMonad : Monad (Spectrum.{u, v} (IndexingSet.univ : IndexingSet U))
  /-- The structure of a `C`-algebra on `TX`. -/
  action : ∀ X, C.Action (toMonad.obj X)
  /-- `Tf : TX → TY` is a map of `C`-algebras. -/
  isHom_map : ∀ {X Y} (f : X ⟶ Y), OperadOverL.IsHom (action X) (action Y) (toMonad.map f)
  /-- The product `TTX → TX` is a map of `C`-algebras. -/
  isHom_mu : ∀ X, OperadOverL.IsHom (action (toMonad.obj X)) (action X) (toMonad.μ.app X)
  /-- Every map `f : X → Y` to a `C`-algebra extends to exactly one map of `C`-algebras
  `TX → Y`. -/
  universal : ∀ {X Y} (b : C.Action Y) (f : X ⟶ Y), ∃! φ : toMonad.obj X ⟶ Y,
    OperadOverL.IsHom (action X) b φ ∧ toMonad.η.app X ≫ φ = f

namespace OperadMonad

variable {C : OperadOverL.{u, w} U} (T : OperadMonad.{u, v, w} C)

theorem eta_map {X Y : Spectrum.{u, v} (IndexingSet.univ : IndexingSet U)} (f : X ⟶ Y) (V)
    (x : X.obj.space V) : (T.toMonad.η.app Y).hom.map V (f.hom.map V x) =
      (T.toMonad.map f).hom.map V ((T.toMonad.η.app X).hom.map V x) :=
  congrArg (fun g : X ⟶ T.toMonad.obj Y => g.hom.map V x) (T.toMonad.η.naturality f)

/-- Simplicial `C`-algebras. -/
abbrev SimplicialAlgebra : Type _ := SimplicialObject T.toMonad.Algebra

/-- The cotriple resolution `Tⁿ⁺¹X` of a `C`-algebra `X`. -/
abbrev CotripleResolution (X : T.toMonad.Algebra) : Type _ := T.toMonad.adj.BarResolution X

/-- The space of maps of `C`-algebras, a subspace of the space of maps of spectra. -/
instance (A E : T.toMonad.Algebra) : TopologicalSpace (A ⟶ E) :=
  .induced (fun f => f.f) inferInstance

/-- The spaces of maps of `C`-algebras `A → E` as a functor of `A`. -/
def algebraHomSpace (E : T.toMonad.Algebra) : T.toMonad.Algebraᵒᵖ ⥤ TopCat.{max u v} where
  obj A := TopCat.of (A.unop ⟶ E)
  map g := TopCat.ofHom ⟨fun f => g.unop ≫ f, by
    refine continuous_induced_rng.2 (continuous_induced_rng.2 (continuous_induced_rng.2
      (continuous_pi fun V => ?_)))
    exact (ContinuousMap.continuous_precomp (g.unop.f.hom.map V)).comp
      ((continuous_apply V).comp (continuous_induced_dom.comp
        (continuous_induced_dom.comp continuous_induced_dom)))⟩
  map_id _ := TopCat.ext fun f => Category.id_comp f
  map_comp _ _ := TopCat.ext fun f => Category.assoc _ _ f

/-- The cosimplicial space of maps of `C`-algebras from a cotriple resolution of `X` to `E`. -/
def mappingSpace {X : T.toMonad.Algebra} (B : T.CotripleResolution X) (E : T.toMonad.Algebra) :
    CosimplicialObject TopCat.{max u v} :=
  B.toAugmented.left.rightOp ⋙ T.algebraHomSpace E

end OperadMonad

end ComplementaryLemmas
