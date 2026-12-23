import Canon.Lemmas.AdditionalLemmas.FramedCurves.Basic

/-!
# Equal tuples of framed curves

A tuple of framed curves depends only on the functions near the places over the box.
-/

open CategoryTheory Opposite Simplicial Bundle HigherBord
open scoped Topology

noncomputable section

namespace AdditionalLemmas.FramedCurves

variable {r k l m : ℕ} {I : IntSimplex k l} {h h' : ℝ × (Fin (l + 1) → ℝ) → ℝ}
  {ι : Type*} [Finite ι] {p : ι → Fin r → ℝ} {f : ι → ℝ}

/-- Over the box every place in `U` is one in `U'`, and `h` agrees with `h'` near it. -/
def IsPart (I : IntSimplex k l) (h : ℝ × (Fin (l + 1) → ℝ) → ℝ) (U : Set ℝ)
    (h' : ℝ × (Fin (l + 1) → ℝ) → ℝ) (U' : Set ℝ) : Prop :=
  ∀ x ∈ U, ∀ s : ExtSimplex l, (fun _ => h (x, s.1), s) ∈ boxFamily (fun _ : Fin 1 => I) →
    x ∈ U' ∧ ∀ᶠ y in 𝓝 x, h (y, s.1) = h' (y, s.1)

theorem isPart_of_eq {U : Set ℝ} (hh : ∀ y (s : ExtSimplex l), h (y, s.1) = h' (y, s.1)) :
    IsPart I h U h' U :=
  fun _ hx s _ => ⟨hx, .of_forall fun y => hh y s⟩

/-- Pointed maps unite the sets of places, and only the places over the box count. -/
theorem tuple_gamma_eq {m' : ℕ} {V : Fin m → Set ℝ} {hV : ∀ β, IsCut I h (V β)}
    {hd : Pairwise (Function.onFun Disjoint V)} {hp : Function.Injective p} {hf : ∀ i, f i ≠ 0}
    (e : Fin (m + 1) → Fin (m' + 1)) {V' : Fin m' → Set ℝ} {hV' : ∀ j, IsCut I h' (V' j)}
    {hd' : Pairwise (Function.onFun Disjoint V')}
    (h1 : ∀ β j, e β.succ = j.succ → IsPart I h (V β) h' (V' j))
    (h2 : ∀ j, IsPart I h' (V' j) h (⋃ β, ⋃ (_ : e β.succ = j.succ), V β)) :
    (tuple hV hd hp hf).gamma e = tuple hV' hd' hp hf := by
  refine Subtype.ext (Prod.ext rfl (funext fun j => Set.Subset.antisymm ?_ ?_))
  · exact Set.iUnion₂_subset fun β hβ => Set.iUnion_mono fun i => curve_subset (h1 β j hβ)
  · refine Set.iUnion_subset fun i => (curve_subset (h2 j)).trans ?_
    simp only [← iUnion_curve]
    exact Set.iUnion₂_mono fun β _ => Set.subset_iUnion (fun i => curve I h (V β) (p i) (f i)) i

/-- Only the places over the box count. -/
theorem tuple_eq {V V' : Fin m → Set ℝ} {hV : ∀ β, IsCut I h (V β)} {hV' : ∀ β, IsCut I h' (V' β)}
    {hd : Pairwise (Function.onFun Disjoint V)} {hd' : Pairwise (Function.onFun Disjoint V')}
    {hp : Function.Injective p} {hf : ∀ i, f i ≠ 0} (h1 : ∀ β, IsPart I h (V β) h' (V' β))
    (h2 : ∀ β, IsPart I h' (V' β) h (V β)) : tuple hV hd hp hf = tuple hV' hd' hp hf :=
  Subtype.ext (Prod.ext rfl (funext fun β => Set.Subset.antisymm
    (Set.iUnion_mono fun _ => curve_subset (h1 β)) (Set.iUnion_mono fun _ => curve_subset (h2 β))))

/-- The curves over one set of places, as a tuple with one entry. -/
def single {U : Set ℝ} (hc : IsCut I h U) (hp : Function.Injective p) (hf : ∀ i, f i ≠ 0) :
    StableStrTuple (EuclideanSpace ℝ (Fin 1)) (Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 1 1
      (fun _ => k) l :=
  tuple (V := fun _ => U) (fun _ => hc) Subsingleton.pairwise hp hf

/-- The curves over selected intervals. -/
theorem single_reindex {U : Set ℝ} (hc : IsCut I h U) (hp : Function.Injective p)
    (hf : ∀ i, f i ≠ 0) {k' : ℕ} (e : Fin (k' + 1) →o Fin (k + 1)) :
    (single hc hp hf).reindex (fun _ => e) = single (hc.reindex e) hp hf :=
  tuple_reindex e

/-- The class of a curve in the space of framed bordisms of its shape. -/
def component {I : IntSimplex k 0} {h : ℝ × (Fin (0 + 1) → ℝ) → ℝ} {U : Set ℝ} (hc : IsCut I h U)
    (hp : Function.Injective p) (hf : ∀ i, f i ≠ 0) :
    SSet.π₀ (((PBordFrGamma 1 1).obj (1 : ℕ)).obj (op fun _ => ⦋k⦌)) :=
  SSet.π₀.mk (X := ((PBordFrGamma 1 1).obj (1 : ℕ)).obj (op fun _ => ⦋k⦌)) (single hc hp hf)

/-- The ends of a family of curves are joined by a path. -/
theorem component_spatial {I : IntSimplex k 1} {h : ℝ × (Fin (1 + 1) → ℝ) → ℝ} {U : Set ℝ}
    (hc : IsCut I h U) (hp : Function.Injective p) (hf : ∀ i, f i ≠ 0) :
    component (hc.spatial fun _ : Fin (0 + 1) => 0) hp hf =
      component (hc.spatial fun _ : Fin (0 + 1) => 1) hp hf :=
  SSet.π₀.sound (SSet.Edge.mk (single hc hp hf) (tuple_spatial (fun _ : Fin (0 + 1) => 0))
    (tuple_spatial (fun _ : Fin (0 + 1) => 1)))

/-- Curves that agree over the box have one class. -/
theorem component_eq {I I' : IntSimplex k 0} {h h' : ℝ × (Fin (0 + 1) → ℝ) → ℝ} {U U' : Set ℝ}
    {hc : IsCut I h U} {hc' : IsCut I' h' U'} {hp : Function.Injective p} {hf : ∀ i, f i ≠ 0}
    (hI : I = I') (h1 : IsPart I h U h' U') (h2 : IsPart I h' U' h U) :
    component hc hp hf = component hc' hp hf := by
  subst hI
  exact congrArg (SSet.π₀.mk (X := ((PBordFrGamma 1 1).obj (1 : ℕ)).obj (op fun _ => ⦋k⦌)))
    (tuple_eq (fun _ => h1) fun _ => h2)

end AdditionalLemmas.FramedCurves
