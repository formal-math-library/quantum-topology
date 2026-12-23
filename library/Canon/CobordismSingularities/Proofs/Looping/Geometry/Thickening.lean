import Canon.Bordism.Higher.FramedAction
import Canon.CobordismSingularities.Collar.Proofs.Front
import Canon.CobordismSingularities.Proofs.Looping.Geometry.HeadSets
import Canon.CobordismSingularities.Proofs.Looping.Suspension

/-!
# The thickening of the suspension

A head and a tuple of structured bordisms in `d` directions give a tuple in `d + 1` directions:
the tuple thickened by a looped direction, over the intervals selected by the head.  Over a
constant head it is empty, so this is a map from the suspension of the bordisms in `d` directions
to the bordisms in `d + 1`, natural in the indices and in the structures.

## Main definitions

* `CobordismSingularities.Looping.thickenHead φ p`: the thickened tuple over a head.
* `CobordismSingularities.Looping.thickenSusp F E n d`: the map out of the suspension;
  `thickenSuspFr n d` for framed bordisms.

## Main results

* `CobordismSingularities.Looping.thickenHead_postcomp`, `thickenHead_rotate`
* `CobordismSingularities.Looping.thickenPlain_frontPlain`: thickened cells go to thickened cells.
-/

open CategoryTheory Simplicial Opposite Bundle HigherBord HigherCat CobordismLow
open CobordismSingularities.Collar

noncomputable section

namespace CobordismSingularities.Looping

variable {d l l' q q' n : ℕ} {k k' : Fin (d + 1) → ℕ} {X X' : Type} [TopologicalSpace X]
  [TopologicalSpace X'] {F F' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] {E : X → Type} {E' : X' → Type}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  [∀ x, AddCommGroup (E' x)] [∀ x, Module ℝ (E' x)] [TopologicalSpace (TotalSpace F' E')]
  [∀ x, TopologicalSpace (E' x)] [FiberBundle F' E'] [VectorBundle ℝ F' E']

/-- The thickened tuple over the intervals selected by a head. -/
def thickenHead (φ : Fin (k 0 + 1) →o Fin 2)
    (p : StableStrTuple F E n d q (fun i => k i.succ) l) : StableStrTuple F E n (d + 1) q k l :=
  ⟨(headIntervals φ p.1.1, fun β => headGraph φ p.1.1 (p.1.2 β)), by
    let k₁ : Fin (d + 1) → ℕ := Fin.cons 1 fun i => k i.succ
    let g : ∀ i, Fin (k i + 1) →o Fin (k₁ i + 1) :=
      Fin.cases (motive := fun i => Fin (k i + 1) →o Fin (k₁ i + 1)) φ fun _ => OrderHom.id
    have e : (fun i => (thickenIntervals k₁ p.1.1 i).reindex (g i)) = headIntervals φ p.1.1 := by
      funext i
      induction i using Fin.cases <;> rfl
    have h := ((thickenPlain (k := k₁) Nat.one_pos p).reindex g).2
    simp only [StableStrTuple.reindex, thickenPlain, e] at h
    exact h⟩

/-- Over a head that sends exactly the first interval to the first one it is the thickened
tuple. -/
theorem thickenHead_eq_thickenPlain (hk : 0 < k 0) {φ : Fin (k 0 + 1) →o Fin 2}
    (hφ : ∀ j, (φ j : ℕ) = 0 ↔ (j : ℕ) = 0)
    (p : StableStrTuple F E n d q (fun i => k i.succ) l) :
    thickenHead φ p = thickenPlain hk p := by
  have e : headIntervals φ p.1.1 = thickenIntervals k p.1.1 := by
    funext i
    induction i using Fin.cases with
    | zero => exact reindex_gapIntervals φ hφ
    | succ i => rfl
  refine Subtype.ext (Prod.ext e (funext fun β => Set.inter_eq_left.2 ?_))
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨r, hr⟩ := p.2.1
  obtain ⟨σ, hI, hG⟩ := hr β
  rw [← hG] at hw
  obtain ⟨x, rfl⟩ := hw
  show _ ∈ boxFamily (headIntervals φ p.1.1)
  rw [e]
  refine (cons_half_mem_boxFamily hk _).2 ?_
  rw [← hI]
  exact σ.subset_box _ x.2.1

/-- Selecting intervals of a thickened tuple. -/
theorem thickenHead_reindex (φ : Fin (k 0 + 1) →o Fin 2)
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1))
    (p : StableStrTuple F E n d q (fun i => k i.succ) l) :
    (thickenHead φ p).reindex g = thickenHead (φ.comp (g 0)) (p.reindex fun i => g i.succ) :=
  Subtype.ext (Prod.ext (headIntervals_reindex φ _ g)
    (funext fun β => headGraph_reindex φ _ g (p.1.2 β)))

/-- Thickening commutes with the maps of parameters. -/
theorem thickenHead_spatial (φ : Fin (k 0 + 1) →o Fin 2) (f : Fin (l' + 1) → Fin (l + 1))
    (p : StableStrTuple F E n d q (fun i => k i.succ) l) :
    (thickenHead φ p).spatial f = thickenHead φ (p.spatial f) :=
  Subtype.ext (Prod.ext (headIntervals_spatial φ _ f)
    (funext fun β => headGraph_spatial φ _ f (p.1.2 β)))

/-- Thickening commutes with unions over the fibres of pointed maps. -/
theorem thickenHead_gamma (φ : Fin (k 0 + 1) →o Fin 2) (f : Fin (q + 1) → Fin (q' + 1))
    (p : StableStrTuple F E n d q (fun i => k i.succ) l) :
    (thickenHead φ p).gamma f = thickenHead φ (p.gamma f) :=
  Subtype.ext (Prod.ext rfl (funext fun _ => ((headGraph_iUnion φ _ _).trans
    (Set.iUnion_congr fun _ => headGraph_iUnion φ _ _)).symm))

/-- Over a constant head only the intervals matter. -/
theorem thickenHead_congr_const {φ : Fin (k 0 + 1) →o Fin 2} {a : Fin 2} (h : ∀ j, φ j = a)
    {p p' : StableStrTuple F E n d q (fun i => k i.succ) l} (e : p.1.1 = p'.1.1) :
    thickenHead φ p = thickenHead φ p' :=
  Subtype.ext (Prod.ext (congrArg (headIntervals φ) e) (funext fun _ =>
    (headGraph_of_const h _ _).trans (headGraph_of_const h _ _).symm))

/-- Thickening commutes with following the structures by fibrewise isomorphisms. -/
theorem thickenHead_postcomp {Φ : ExtSimplex l × TotalSpace F E → TotalSpace F' E'}
    (hΦ : IsFibrewiseIso Φ) (φ : Fin (k 0 + 1) →o Fin 2)
    (p : StableStrTuple F E n d q (fun i => k i.succ) l) :
    thickenHead φ (p.postcomp Φ hΦ) = (thickenHead φ p).postcomp Φ hΦ := by
  refine Subtype.ext (Prod.ext rfl (funext fun β => ?_))
  ext z
  constructor
  · rintro ⟨⟨_, ⟨w, hw, rfl⟩, rfl⟩, h⟩
    exact ⟨thickenGraph w, ⟨⟨w, hw, rfl⟩, h⟩, rfl⟩
  · rintro ⟨_, ⟨⟨w, hw, rfl⟩, h⟩, rfl⟩
    exact ⟨⟨GraphInf.post Φ w, ⟨w, hw, rfl⟩, rfl⟩, h⟩

/-- Thickening commutes with rotating the framings. -/
theorem thickenHead_rotate (γ : C(ExtSimplex l, Matrix.orthogonalGroup (Fin n) ℝ))
    (φ : Fin (k 0 + 1) →o Fin 2)
    (p : StableStrTuple (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n d q (fun i => k i.succ) l) :
    thickenHead φ (p.rotate γ) = (thickenHead φ p).rotate γ :=
  thickenHead_postcomp (isFibrewiseIso_rotateTotal γ) φ p

/-! ### The map out of the suspension -/

/-- The thickened tuple of a head and a value at the tail of an index. -/
def thickenValue {Y : Local.Index (d + 1)} {L : SimplexCategoryᵒᵖ} (φ : Y.2.unop 0 ⟶ ⦋1⦌)
    (a : ((Functor.uncurry.obj (PBordStrGamma F E n d)).obj ((tailIndex d).obj Y)).obj L) :
    ((Functor.uncurry.obj (PBordStrGamma F E n (d + 1))).obj Y).obj L :=
  thickenHead (k := fun i => (Y.2.unop i).len) (q := Y.1) (l := L.unop.len) φ.toOrderHom a

/-- Thickened values are natural in the index. -/
theorem thickenValue_map {Y Y' : Local.Index (d + 1)} (f : Y ⟶ Y') {L : SimplexCategoryᵒᵖ}
    (φ : Y.2.unop 0 ⟶ ⦋1⦌)
    (a : ((Functor.uncurry.obj (PBordStrGamma F E n d)).obj ((tailIndex d).obj Y)).obj L) :
    ((Functor.uncurry.obj (PBordStrGamma F E n (d + 1))).map f).app L (thickenValue φ a) =
      thickenValue (f.2.unop 0 ≫ φ)
        (((Functor.uncurry.obj (PBordStrGamma F E n d)).map ((tailIndex d).map f)).app L a) :=
  (congrArg (StableStrTuple.reindex fun i => (f.2.unop i).toOrderHom)
    (thickenHead_gamma (k := fun i => (Y.2.unop i).len) φ.toOrderHom f.1.hom.toFun a)).trans
    (thickenHead_reindex φ.toOrderHom (fun i => (f.2.unop i).toOrderHom) _)

/-- The zero map of the labels does not change a value over a constant head. -/
theorem thickenValue_fixHead {Y : Local.Index (d + 1)} {L : SimplexCategoryᵒᵖ}
    (φ : Y.2.unop 0 ⟶ ⦋1⦌)
    (a : ((Functor.uncurry.obj (PBordStrGamma F E n d)).obj ((tailIndex d).obj Y)).obj L) :
    thickenValue φ (fixHead _ φ a) = thickenValue φ a := by
  by_cases h : IsConstHead φ
  · rw [fixHead_of_isConstHead h]
    obtain ⟨i, hi⟩ := h
    refine thickenHead_congr_const hi ?_
    funext j
    rfl
  · rw [fixHead_of_not h]

variable (F E) in
/-- The thickening as a map out of the suspension. -/
def thickenSusp (n d : ℕ) : (arrowSusp d).obj (Functor.uncurry.obj (PBordStrGamma F E n d)) ⟶
    Functor.uncurry.obj (PBordStrGamma F E n (d + 1)) where
  app Y :=
    { app := fun L => ↾fun p : HeadPair (Functor.uncurry.obj (PBordStrGamma F E n d)) Y L =>
        thickenValue p.1.1 p.1.2
      naturality := fun _ _ w => ConcreteCategory.hom_ext _ _
        fun p : HeadPair (Functor.uncurry.obj (PBordStrGamma F E n d)) Y _ =>
          (thickenHead_spatial (k := fun i => (Y.2.unop i).len) (q := Y.1) p.1.1.toOrderHom
            w.unop.toOrderHom p.1.2).symm }
  naturality _ _ f := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _
    fun p =>
      (thickenValue_fixHead _ _).trans (thickenValue_map f p.1.1 p.1.2).symm

/-- The thickening of the framed bordisms out of the suspension. -/
abbrev thickenSuspFr (n d : ℕ) : (arrowSusp d).obj (Functor.uncurry.obj (PBordFrGamma n d)) ⟶
    Functor.uncurry.obj (PBordFrGamma n (d + 1)) :=
  thickenSusp (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n d

/-- A family thickened by `c` directions, thickened once more, is thickened by `c + 1`. -/
theorem thickenPlain_frontPlain {d₀ c : ℕ} {J : ℕ → ∀ k, IntSimplex k l} {K : Fin d₀ → ℕ}
    (hd : c + d₀ = d) (hd' : (c + 1) + d₀ = d + 1) (hk₀ : 0 < k 0)
    (hk : ∀ i : Fin d, (i : ℕ) < c → 0 < k i.succ)
    (hK : ∀ (i : Fin d₀) (j : Fin d), (j : ℕ) = c + i → k j.succ = K i)
    (hk' : ∀ i : Fin (d + 1), (i : ℕ) < c + 1 → 0 < k i)
    (hK' : ∀ (i : Fin d₀) (j : Fin (d + 1)), (j : ℕ) = c + 1 + i → k j = K i)
    (p : StableStrTuple F E n d₀ q K l) (hI : p.1.1 = fun i : Fin d₀ => J i (K i)) :
    thickenPlain hk₀ (frontPlain hd hk hK p hI) = frontPlain hd' hk' hK' p hI :=
  Subtype.ext (Prod.ext (frontIntervals_succ J c k).symm (funext fun β => by
    show thickenGraph '' (frontGraph hd '' p.1.2 β) = frontGraph hd' '' p.1.2 β
    rw [frontGraph_succ hd hd', Set.image_comp]))

end CobordismSingularities.Looping
