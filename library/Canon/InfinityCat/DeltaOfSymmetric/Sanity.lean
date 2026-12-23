import Canon.InfinityCat.DeltaOfSymmetric
import Canon.InfinityCat.DeltaMonoidal.Sanity
import Canon.InfinityCat.SymmetricMonoidal.Sanity
import Canon.Lemmas.InfinityCat.MonoidBar
import Canon.Lemmas.InfinityCat.DeltaCut
import Canon.Lemmas.InfinityCat.ElementsPullback
import Canon.Lemmas.InfinityCat.TruthValuesMonoidal
import Canon.Lemmas.InfinityCat.CutBaseChange
import Canon.Lemmas.InfinityCat.ElementsSymmetry
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Tests: tensor products that come from a symmetric monoidal structure

Tests of `InfinityCat.IsDeltaOfSymmetric`.

* Existence and uniqueness: every map to the nerve of the pointed finite sets has a pullback
  along the cut functor, any two are isomorphic over the nerve of the opposite of `Δⁿ`, and the
  notion is invariant under such isomorphisms.
* What it gives: for a symmetric monoidal infinity-category the result is an infinity-category
  with `n` compatible tensor products; its objects over `I` are the objects over the pointed
  set of the cells of `I`, and its underlying infinity-category is the given one.
* A real example: the truth values with disjunction give, for every `n`, the truth values with
  `n` compatible tensor products; the underlying infinity-category has exactly two objects.
* A real example with a non-trivial tensor product: the infinity-category with one tensor
  product of a commutative monoid, given by its bar construction, comes from the symmetric
  monoidal infinity-category of the monoid.
* Failing examples: the empty simplicial set, and the identity of the nerve of the opposite of
  `Δⁿ` (the one-object infinity-category with its `n` tensor products), do not come from the
  truth values; a simplicial set over the base that does not have the right objects does not
  come from a given `q`.
* Symmetry: what comes from a coCartesian fibration over the nerve of the pointed finite sets
  inherits the permutations of the cells.  So the infinity-category with one tensor product
  given by a monoid comes from one only if the monoid is commutative, and the one given by the
  permutations of three points comes from none: a tensor product that is not commutative is
  not symmetric.  Together: the one given by a monoid comes from a symmetric monoidal
  infinity-category exactly when the monoid is commutative.
* The numbering of the cells: the structure map carries an edge over the edge of a cell to an
  edge over the edge `ρ` of the number of the cell, and the cell `(c₀, c₁)` of `([a], [b])`
  has the number `c₀ b + c₁`.
* Two tensor products: over `Δ²`, what comes from the symmetric monoidal infinity-category of
  a commutative monoid has the multiplication of the monoid as each of its two tensor
  products.
-/

namespace InfinityCat

namespace DeltaOfSymmetricSanity

universe u

open CategoryTheory SSet Simplicial Opposite Limits

variable {n : ℕ} {C C' V : SSet.{u}} {q : V ⟶ NFin.{u}} {p : C ⟶ NDelta.{u} n}

/-! ### Existence, uniqueness, invariance -/

/-- Every map to the nerve of the pointed finite sets has a pullback along the cut functor:
the chosen pullback comes from it. -/
theorem isDeltaOfSymmetric_pullback_snd (q : V ⟶ NFin.{u}) (n : ℕ) :
    IsDeltaOfSymmetric q (pullback.snd q (NDelta.cut.{u} n)) :=
  ⟨pullback.fst _ _, IsPullback.of_hasPullback _ _⟩

/-- Two simplicial sets over the nerve of the opposite of `Δⁿ` that come from the same `q`
are isomorphic over it. -/
theorem exists_iso_comp_eq {p' : C' ⟶ NDelta.{u} n} (h : IsDeltaOfSymmetric q p)
    (h' : IsDeltaOfSymmetric q p') : ∃ e : C ≅ C', e.hom ≫ p' = p := by
  obtain ⟨t, sq⟩ := h
  obtain ⟨t', sq'⟩ := h'
  exact ⟨sq.isoIsPullback _ _ sq', sq.isoIsPullback_hom_snd _ _ sq'⟩

/-- The notion is invariant under isomorphisms over the nerve of the opposite of `Δⁿ`. -/
theorem isDeltaOfSymmetric_iso_comp (h : IsDeltaOfSymmetric q p) (e : C' ≅ C) :
    IsDeltaOfSymmetric q (e.hom ≫ p) := by
  obtain ⟨t, sq⟩ := h
  exact ⟨e.hom ≫ t, sq.of_iso e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp)
    (by simp) (by simp)⟩

/-- The chosen pullback is, up to isomorphism over the base, the only one. -/
theorem isDeltaOfSymmetric_iff_exists_iso (q : V ⟶ NFin.{u}) (p : C ⟶ NDelta.{u} n) :
    IsDeltaOfSymmetric q p ↔
      ∃ e : C ≅ pullback q (NDelta.cut.{u} n), e.hom ≫ pullback.snd _ _ = p := by
  constructor
  · intro h
    exact exists_iso_comp_eq h (isDeltaOfSymmetric_pullback_snd q n)
  · rintro ⟨e, rfl⟩
    exact isDeltaOfSymmetric_iso_comp (isDeltaOfSymmetric_pullback_snd q n) e

/-! ### What it gives -/

/-- What comes from a symmetric monoidal infinity-category is an infinity-category with `n`
compatible tensor products. -/
theorem isDeltaMonoidal (hq : IsSymmetricMonoidal q) (h : IsDeltaOfSymmetric q p) :
    IsDeltaMonoidal n p := by
  obtain ⟨t, sq⟩ := h
  exact isDeltaMonoidal_of_isPullback_cut sq hq

/-- The fibre over `I` is the fibre of `q` over the pointed set `{*, 1, …, i₁ ⋯ iₙ}` of the
cells of `I`. -/
theorem nonempty_fibre_iso (h : IsDeltaOfSymmetric q p) (I : Fin n → SimplexCategory) :
    Nonempty ((fibre p (NDelta.pt I) : SSet.{u}) ≅
      (fibre q (NFin.pt (DeltaN.numCells I)) : SSet.{u})) := by
  obtain ⟨t, sq⟩ := h
  obtain ⟨e, -⟩ := exists_fibre_iso_of_isPullback_cut sq I
  exact ⟨e⟩

/-- The underlying infinity-category is the underlying infinity-category of `q`. -/
theorem nonempty_deltaUnderlying_iso (h : IsDeltaOfSymmetric q p) :
    Nonempty ((deltaUnderlying n p : SSet.{u}) ≅ (underlying q : SSet.{u})) := by
  obtain ⟨t, sq⟩ := h
  obtain ⟨e, -⟩ := exists_deltaUnderlying_iso_of_isPullback_cut sq
  exact ⟨e⟩

/-- The tensor products are computed in `q`: over every edge of the base, from every object,
there is a coCartesian edge whose image is coCartesian for `q`.  Over the edges of the active
morphisms from the corolla these are the edges that compute the tensor products. -/
theorem exists_isCoCartesianEdge_app {t : C ⟶ V} (sq : IsPullback t p q (NDelta.cut.{u} n))
    (hq : IsCoCartesianFibration q) (x : C _⦋0⦌) (f : (NDelta.{u} n) _⦋1⦌)
    (hf : (NDelta.{u} n).δ 1 f = p.app _ x) :
    ∃ e : C _⦋1⦌, C.δ 1 e = x ∧ p.app _ e = f ∧ IsCoCartesianEdge p e ∧
      IsCoCartesianEdge q (t.app _ e) := by
  have hw : ∀ (Δ : SimplexCategoryᵒᵖ) (a : C.obj Δ),
      q.app Δ (t.app Δ a) = (NDelta.cut.{u} n).app Δ (p.app Δ a) :=
    fun Δ a => congrArg (fun φ => φ.app Δ a) sq.w
  obtain ⟨e, he1, hep, hco⟩ := hq.2 (t.app _ x) ((NDelta.cut.{u} n).app _ f)
    (by rw [← δ_naturality_apply, hf, hw])
  obtain ⟨e', he't, he'p⟩ := exists_app_of_isPullback sq e f hep
  refine ⟨e', app_ext_of_isPullback sq ?_ ?_, he'p,
    IsCoCartesianEdge.of_isPullback sq (he't ▸ hco), he't ▸ hco⟩
  · rw [δ_naturality_apply, he't, he1]
  · rw [δ_naturality_apply, he'p, hf]

/-- The objects over the corolla are exactly the objects of `q` over `{*, 1}`: every such
object of `q` is the image of exactly one object over the corolla. -/
theorem existsUnique_vertex_over_corolla {t : C ⟶ V} (sq : IsPullback t p q (NDelta.cut.{u} n))
    (x : V _⦋0⦌) (hx : q.app _ x = NFin.pt 1) :
    ∃! a : C _⦋0⦌, t.app _ a = x ∧ p.app _ a = NDelta.corolla n := by
  obtain ⟨a, ha, hp⟩ := exists_app_of_isPullback sq x (NDelta.corolla n)
    (by rw [hx, NDelta.cut_corolla])
  exact ⟨a, ⟨ha, hp⟩, fun b hb => app_ext_of_isPullback sq (hb.1.trans ha.symm)
    (hb.2.trans hp.symm)⟩

/-- If `q` has an object over `{*, 1}`, then what comes from `q` has an object over the
corolla. -/
theorem exists_vertex_over_corolla (h : IsDeltaOfSymmetric q p) (x : V _⦋0⦌)
    (hx : q.app _ x = NFin.pt 1) : ∃ a : C _⦋0⦌, p.app _ a = NDelta.corolla n := by
  obtain ⟨t, sq⟩ := h
  obtain ⟨a, ha, -⟩ := existsUnique_vertex_over_corolla sq x hx
  exact ⟨a, ha.2⟩

/-! ### A real example: the truth values with disjunction -/

/-- The truth values with `n` compatible tensor products: the pullback of the symmetric
monoidal infinity-category of truth values along the cut functor. -/
noncomputable abbrev truthProj (n : ℕ) :
    pullback PropFam.proj.{u} (NDelta.cut.{u} n) ⟶ NDelta.{u} n :=
  pullback.snd _ _

/-- The truth values with `n` compatible tensor products come from the symmetric monoidal
infinity-category of truth values. -/
theorem isDeltaOfSymmetric_truthProj (n : ℕ) :
    IsDeltaOfSymmetric PropFam.proj.{u} (truthProj.{u} n) :=
  isDeltaOfSymmetric_pullback_snd _ n

/-- They form an infinity-category with `n` compatible tensor products. -/
theorem isDeltaMonoidal_truthProj (n : ℕ) : IsDeltaMonoidal n (truthProj.{u} n) :=
  isDeltaMonoidal PropFam.isSymmetricMonoidal_proj (isDeltaOfSymmetric_truthProj n)

/-- The two truth values, as objects of the symmetric monoidal infinity-category of truth
values over `{*, 1}`. -/
theorem exists_truth_values :
    ∃ x y : (nerve PropFam.{u}) _⦋0⦌, PropFam.proj.{u}.app _ x = NFin.pt 1 ∧
      PropFam.proj.{u}.app _ y = NFin.pt 1 ∧ x ≠ y := by
  obtain ⟨f, hf⟩ := PropFam.isThin.{u}.2.2.2 Δ[0] (fun _ => True) (fun _ => trivial)
    (fun _ h => h)
  obtain ⟨g, hg⟩ := PropFam.isThin.{u}.2.2.2 Δ[0] (fun _ => False) (fun _ => trivial)
    (fun _ h => h)
  let v : (Δ[0] : SSet.{u}) _⦋0⦌ := yonedaEquiv (𝟙 _)
  refine ⟨(f.app _ v).1, (g.app _ v).1, ?_, ?_, fun h => ?_⟩
  · exact (vertex_mem_fibre_iff _ _ _).1 (f.app _ v).2
  · exact (vertex_mem_fibre_iff _ _ _).1 (g.app _ v).2
  · have h' : f.app _ v = g.app _ v := Subtype.ext h
    exact (hg v).1 (h' ▸ (hf v).2 trivial)

/-- Whatever comes from the truth values has at least two objects over the corolla: the
underlying infinity-category is not a point. -/
theorem exists_ne_over_corolla (h : IsDeltaOfSymmetric PropFam.proj.{u} p) :
    ∃ a b : C _⦋0⦌, p.app _ a = NDelta.corolla n ∧ p.app _ b = NDelta.corolla n ∧ a ≠ b := by
  obtain ⟨t, sq⟩ := h
  obtain ⟨x, y, hx, hy, hxy⟩ := exists_truth_values.{u}
  obtain ⟨a, ha, -⟩ := existsUnique_vertex_over_corolla sq x hx
  obtain ⟨b, hb, -⟩ := existsUnique_vertex_over_corolla sq y hy
  exact ⟨a, b, ha.2, hb.2, fun hab => hxy (ha.1.symm.trans ((congrArg _ hab).trans hb.1))⟩

/-! ### Failing examples -/

/-- A simplicial set without vertices over the nerve of the opposite of `Δⁿ` does not come
from any `q` that has an object over `{*, 1}`. -/
theorem not_isDeltaOfSymmetric_of_isEmpty (x : V _⦋0⦌) (hx : q.app _ x = NFin.pt 1)
    [IsEmpty (C _⦋0⦌)] : ¬ IsDeltaOfSymmetric q p := fun h =>
  (exists_vertex_over_corolla h x hx).elim fun a _ => isEmptyElim a

/-- The empty simplicial set does not come from the identity of the nerve of the pointed
finite sets, whose pullback along the cut functor is the nerve of the opposite of `Δⁿ`. -/
theorem not_isDeltaOfSymmetric_id_bot (n : ℕ) :
    ¬ IsDeltaOfSymmetric (𝟙 NFin.{u}) (⊥ : (NDelta.{u} n).Subcomplex).ι := by
  have : IsEmpty (((⊥ : (NDelta.{u} n).Subcomplex) : SSet.{u}) _⦋0⦌) := ⟨fun a => a.2.elim⟩
  exact not_isDeltaOfSymmetric_of_isEmpty (NFin.pt 1) rfl

/-- The identity of the nerve of the opposite of `Δⁿ` comes from the identity of the nerve of
the pointed finite sets. -/
theorem isDeltaOfSymmetric_id_id (n : ℕ) :
    IsDeltaOfSymmetric (𝟙 NFin.{u}) (𝟙 (NDelta.{u} n)) :=
  ⟨NDelta.cut n, IsPullback.of_vert_isIso ⟨by simp⟩⟩

/-- The empty simplicial set does not come from the truth values. -/
theorem not_isDeltaOfSymmetric_bot (n : ℕ) :
    ¬ IsDeltaOfSymmetric PropFam.proj.{u} (⊥ : (NDelta.{u} n).Subcomplex).ι := by
  obtain ⟨x, -, hx, -, -⟩ := exists_truth_values.{u}
  have : IsEmpty (((⊥ : (NDelta.{u} n).Subcomplex) : SSet.{u}) _⦋0⦌) := ⟨fun a => a.2.elim⟩
  exact not_isDeltaOfSymmetric_of_isEmpty x hx

/-- The identity of the nerve of the opposite of `Δⁿ`, the infinity-category with one object
and its `n` tensor products, does not come from the truth values: it has one object over the
corolla, and the truth values have two. -/
theorem not_isDeltaOfSymmetric_id (n : ℕ) :
    ¬ IsDeltaOfSymmetric PropFam.proj.{u} (𝟙 (NDelta.{u} n)) := fun h => by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_ne_over_corolla h
  exact hab (ha.trans hb.symm)

/-! ### Symmetry: a tensor product that is not commutative does not come from `N(Fin_*)` -/

section Symmetry

open DeltaN

/-- What comes from a coCartesian fibration over the nerve of the pointed finite sets is
symmetric.  Let the nerve of the category of elements of a functor `F` on the opposite of `Δⁿ`
come from `q`, let `I` be an object and `π` an injective map of the cells of `I` to
themselves.  Then every element `a` of `F I` has a permuted element `a'`: the member of `a` at
a cell `c` is the member of `a'` at the cell `π c`, and `a` and `a'` have the same image under
every active morphism from the corolla to `I`, that is the same tensor product of all their
members. -/
theorem exists_permuted_element {F : (DeltaN.{u} n)ᵒᵖ ⥤ Type u} (hq : IsCoCartesianFibration q)
    (h : IsDeltaOfSymmetric q (C := nerve F.Elements) (nerveMap (CategoryOfElements.π F)))
    (I : Fin n → SimplexCategory) (π : Cell I → Cell I) (hπ : Function.Injective π)
    (a : F.obj (op (DeltaN.of I))) :
    ∃ a' : F.obj (op (DeltaN.of I)),
      (∀ c : Cell I, F.map (cellHom.{u} I c).op a = F.map (cellHom.{u} I (π c)).op a') ∧
        ∀ f : corolla.{u} n ⟶ DeltaN.of I, IsActive f → F.map f.op a = F.map f.op a' := by
  obtain ⟨t, sq⟩ := h
  let σ : (cut.{u} n).obj (op (DeltaN.of I)) ⟶ (cut.{u} n).obj (op (DeltaN.of I)) :=
    fun i => some (cellEquiv I (π ((cellEquiv I).symm i)))
  obtain ⟨a', ha'⟩ := exists_map_eq_of_isPullback_elements (F := F) (Φ := cut.{u} n) hq sq σ a
  refine ⟨a', fun c => ha' _ _ ?_, fun f hf => ha' _ _ ?_⟩
  · funext i
    obtain ⟨d, rfl⟩ := (cellEquiv I).surjective i
    change (cut.{u} n).map (cellHom.{u} I (π c)).op
      (cellEquiv I (π ((cellEquiv I).symm (cellEquiv I d)))) = _
    rw [Equiv.symm_apply_apply]
    by_cases hd : d = c
    · rw [hd, cut_map_cellHom_self, cut_map_cellHom_self]
    · rw [cut_map_cellHom_of_ne I c fun h => hd ((cellEquiv I).injective h),
        cut_map_cellHom_of_ne I (π c) fun h => hd (hπ ((cellEquiv I).injective h))]
  · have key : ∀ i, (cut.{u} n).map f.op i =
        some (cellEquiv (corolla.{u} n).shape fun _ => (0 : Fin 1)) := by
      intro i
      cases hi : (cut.{u} n).map f.op i with
      | none => exact absurd hi (cut_map_ne_none_of_isActive hf i)
      | some j =>
        have hsub : Subsingleton (Fin (numCells (corolla.{u} n).shape)) := by
          rw [numCells_corolla]
          infer_instance
        exact congrArg some (hsub.elim _ _)
    funext i
    exact (key (cellEquiv I (π ((cellEquiv I).symm i)))).trans (key i).symm

open MonoidBar in
/-- The infinity-category with one tensor product given by a monoid, through its bar
construction, comes from a coCartesian fibration over the nerve of the pointed finite sets
only if the monoid is commutative: the pair `(a, b)` and its permuted pair `(b, a)` have the
same product. -/
theorem mul_comm_of_isDeltaOfSymmetric_monoid {M : Type u} [Monoid M]
    (hq : IsCoCartesianFibration q)
    (h : IsDeltaOfSymmetric q (C := nerve (barFunctor.{u} M).Elements)
      (nerveMap (CategoryOfElements.π (barFunctor M)))) (a b : M) : a * b = b * a := by
  obtain ⟨x', hcell, hact⟩ := exists_permuted_element hq h (fun _ : Fin 1 => ⦋2⦌)
    (fun c k => Fin.rev (c k)) (fun c d hcd => funext fun k => Fin.rev_injective (congrFun hcd k))
    (show (barFunctor M).obj (op (DeltaN.of.{u} fun _ : Fin 1 => ⦋2⦌)) from ![a, b])
  have h0 : a = x' 1 :=
    ((barFunctor_map_cellHom (fun _ : Fin 1 => ⦋2⦌) (fun _ => 0) ![a, b] 0).symm.trans
      (congrFun (hcell fun _ => 0) (0 : Fin 1))).trans
        (barFunctor_map_cellHom (fun _ : Fin 1 => ⦋2⦌) (fun _ => Fin.rev 0) x' 0)
  have h1 : b = x' 0 :=
    ((barFunctor_map_cellHom (fun _ : Fin 1 => ⦋2⦌) (fun _ => 1) ![a, b] 0).symm.trans
      (congrFun (hcell fun _ => 1) (0 : Fin 1))).trans
        (barFunctor_map_cellHom (fun _ : Fin 1 => ⦋2⦌) (fun _ => Fin.rev 1) x' 0)
  have hmul : ∀ x : Fin 2 → M, (barFunctor M).map
      (Quiver.Hom.op (X := corolla.{u} 1) (Y := DeltaN.of fun _ : Fin 1 => ⦋2⦌)
        fun _ => SimplexCategory.δ (1 : Fin 3))
      (show (barFunctor M).obj (op (DeltaN.of.{u} fun _ : Fin 1 => ⦋2⦌)) from x) (0 : Fin 1) =
        x 0 * x 1 := by
    intro x
    have e0 : ((SimplexCategory.δ (1 : Fin 3)).toOrderHom (Fin.castSucc (0 : Fin 1)) : ℕ) = 0 :=
      rfl
    have e1 : ((SimplexCategory.δ (1 : Fin 3)).toOrderHom (Fin.succ (0 : Fin 1)) : ℕ) = 2 := rfl
    change segProd x ((SimplexCategory.δ (1 : Fin 3)).toOrderHom (Fin.castSucc (0 : Fin 1)))
      ((SimplexCategory.δ (1 : Fin 3)).toOrderHom (Fin.succ (0 : Fin 1))) = _
    rw [e0, e1]
    simp [segProd, List.range']
  have hδ : IsActiveMap (SimplexCategory.δ (1 : Fin 3)) := ⟨by decide, by decide⟩
  have hm := congrFun (hact (fun _ => SimplexCategory.δ (1 : Fin 3)) fun _ => hδ) (0 : Fin 1)
  have hm' : a * b = x' 0 * x' 1 := (hmul ![a, b]).symm.trans (hm.trans (hmul x'))
  rw [hm', ← h0, ← h1]

/-- The infinity-category with one tensor product given by the permutations of three points
does not come from any coCartesian fibration over the nerve of the pointed finite sets, in
particular from no symmetric monoidal infinity-category: a tensor product that is not
commutative is not symmetric. -/
theorem not_isDeltaOfSymmetric_perm {V : SSet.{0}} (q : V ⟶ NFin.{0})
    (hq : IsCoCartesianFibration q) :
    ¬ IsDeltaOfSymmetric q (C := nerve (MonoidBar.barFunctor.{0} (Equiv.Perm (Fin 3))).Elements)
      (nerveMap (CategoryOfElements.π (MonoidBar.barFunctor (Equiv.Perm (Fin 3))))) := fun h =>
  absurd (mul_comm_of_isDeltaOfSymmetric_monoid hq h (Equiv.swap (0 : Fin 3) 1) (Equiv.swap 1 2))
    (by decide)

end Symmetry

/-! ### A real example of the source's kind: commutative monoids -/

section CommMonoid

open DeltaN MonoidBar SymmetricMonoidalSanity

variable {M : Type u} [CommMonoid M]

/-- In a commutative monoid the ordered product of the entries of index `a ≤ i < b` is the
product over the set of these indices. -/
theorem segProd_eq_prod_filter {k : ℕ} (x : Fin k → M) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ k) :
    segProd x a b = ∏ c ∈ Finset.univ.filter fun c : Fin k => a ≤ c.val ∧ c.val < b, x c := by
  induction b, hab using Nat.le_induction with
  | base =>
    rw [segProd_self]
    refine (Finset.prod_eq_one fun c hc => ?_).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    omega
  | succ b hab ih =>
    have hbk : b < k := by omega
    rw [← segProd_mul x hab (Nat.le_succ b), ih (by omega), segProd_succ x b hbk]
    have hset : (Finset.univ.filter fun c : Fin k => a ≤ c.val ∧ c.val < b + 1) =
        insert ⟨b, hbk⟩ (Finset.univ.filter fun c : Fin k => a ≤ c.val ∧ c.val < b) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    rw [hset, Finset.prod_insert (by simp), mul_comm]

/-- The numbering of the cells of an object of `Δ¹`: the cell `i` of `[k]` has the number
`i`. -/
def cellOne (I : Fin 1 → SimplexCategory) : Fin (I 0).len ≃ Fin (numCells I) :=
  (Equiv.piUnique fun k : Fin 1 => Fin (I k).len).symm.trans (cellEquiv I)

/-- The value of the cut functor of `Δ¹` on a morphism `g` from `[m]` to `[k]`: the cell `c` of
`[k]` goes to the cell `d` of `[m]` exactly when `g d ≤ c` and `c + 1 ≤ g (d + 1)`. -/
theorem cut_map_cellOne_eq_some_iff {X Y : DeltaN.{u} 1} (g : X ⟶ Y) (c : Fin (Y.shape 0).len)
    (d : Fin (X.shape 0).len) :
    (cut 1).map g.op (cellOne Y.shape c) = some (cellOne X.shape d) ↔
      (g 0).toOrderHom d.castSucc ≤ c.castSucc ∧ c.succ ≤ (g 0).toOrderHom d.succ :=
  (cut_map_eq_some_iff g _ _).trans Fin.forall_fin_one

/-- The map of the functor of a commutative monoid induced by a pointed map `g` multiplies, for
each point `j` other than the base point, the entries at the points that `g` sends to `j`. -/
theorem monoidFunctor_map_apply {m n : FinPtd.{u}} (g : m ⟶ n) (x : Fin m.card → M)
    (j : Fin n.card) : (monoidFunctor M).map g x j = ∏ i with g i = some j, x i :=
  rfl

/-- The bar construction of a commutative monoid `M` is the restriction along the cut functor
of the functor `{*, 1, …, n} ↦ M^n` on pointed finite sets: a monotone map `φ` from `[m]` to
`[k]` multiplies the entries of index `φ j ≤ i < φ (j + 1)`, which are the entries at the cells
that the cut functor sends to the cell `j`. -/
def barIsoCut (M : Type u) [CommMonoid M] : barFunctor M ≅ cut.{u} 1 ⋙ monoidFunctor M :=
  NatIso.ofComponents
    (fun X => (Equiv.arrowCongr (cellOne X.unop.shape) (Equiv.refl M)).toIso) (by
      intro X Y f
      ext x
      funext j'
      obtain ⟨d, rfl⟩ := (cellOne Y.unop.shape).surjective j'
      let φ := (f.unop 0).toOrderHom
      have hmono : (φ d.castSucc : ℕ) ≤ φ d.succ :=
        Fin.le_def.1 (φ.monotone Fin.castSucc_lt_succ.le)
      change barMap φ x ((cellOne Y.unop.shape).symm (cellOne Y.unop.shape d)) =
        (monoidFunctor M).map ((cut 1).map f) (fun i' => x ((cellOne X.unop.shape).symm i'))
          (cellOne Y.unop.shape d)
      rw [Equiv.symm_apply_apply]
      refine Eq.trans ?_ (monoidFunctor_map_apply ((cut 1).map f) _ _).symm
      change segProd x (φ d.castSucc) (φ d.succ) = _
      rw [segProd_eq_prod_filter x _ _ hmono (Nat.lt_succ_iff.1 (φ d.succ).isLt)]
      refine Finset.prod_equiv (cellOne X.unop.shape) (fun c => ?_) (fun c _ => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine Iff.trans ?_ (cut_map_cellOne_eq_some_iff f.unop c d).symm
        simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ]
        exact Iff.rfl
      · exact (congrArg x ((cellOne X.unop.shape).symm_apply_apply c)).symm)

/-- A real example: the infinity-category with one tensor product of a commutative monoid `M`,
the nerve of the category of elements of its bar construction, comes from the symmetric
monoidal infinity-category of `M`, the nerve of the category of elements of the functor
`{*, 1, …, n} ↦ M^n` on pointed finite sets. -/
theorem isDeltaOfSymmetric_monoid (M : Type u) [CommMonoid M] :
    IsDeltaOfSymmetric (n := 1) (C := nerve (barFunctor.{u} M).Elements)
      (nerveMap (CategoryOfElements.π (monoidFunctor M)))
      (nerveMap (CategoryOfElements.π (barFunctor M))) :=
  ⟨_, isPullback_nerveMap_elements_of_iso (cut.{u} 1) (monoidFunctor M) (barIsoCut M)⟩

/-- The infinity-category with one tensor product given by a monoid, through its bar
construction, comes from a symmetric monoidal infinity-category exactly when the monoid is
commutative. -/
theorem exists_isDeltaOfSymmetric_monoid_iff (M : Type u) [Monoid M] :
    (∃ (V : SSet.{u}) (q : V ⟶ NFin.{u}), IsSymmetricMonoidal q ∧
        IsDeltaOfSymmetric q (C := nerve (barFunctor.{u} M).Elements)
          (nerveMap (CategoryOfElements.π (barFunctor M)))) ↔
      ∀ a b : M, a * b = b * a := by
  constructor
  · rintro ⟨V, q, hq, h⟩ a b
    exact mul_comm_of_isDeltaOfSymmetric_monoid hq.isCoCartesianFibration h a b
  · intro hM
    let _ : CommMonoid M := { ‹Monoid M› with mul_comm := hM }
    exact ⟨_, _, isSymmetricMonoidal_monoid M, isDeltaOfSymmetric_monoid M⟩

end CommMonoid

/-! ### The numbering of the cells and the two tensor products of a commutative monoid -/

section Numbering

/-- What the structure map does to the edges of the cells: if `p` is a pullback of `q` along
the nerve of the cut functor by the map `t`, then `t` carries an edge of `C` over the edge of
the cell `c` of `I` to an edge of `V` over the edge `ρ` of the number of `c`. -/
theorem app_cellEdge_of_isPullback {t : C ⟶ V} (sq : IsPullback t p q (NDelta.cut.{u} n))
    (I : Fin n → SimplexCategory) (c : DeltaN.Cell I) (e : C _⦋1⦌)
    (he : p.app _ e = (NDelta.cellEdge.{u} I c).edge) :
    q.app _ (t.app _ e) = (NFin.rho (DeltaN.numCells I) (DeltaN.cellEquiv I c)).edge := by
  have hw := congrArg (fun φ => φ.app (op ⦋1⦌) e) sq.w
  exact hw.trans ((congrArg ((NDelta.cut.{u} n).app _) he).trans (NDelta.cut_cellEdge_edge I c))

/-- The cells of `([a], [b])` are numbered in lexicographic order, the first coordinate being
the most significant one: the cell `(c₀, c₁)` has the number `c₀ b + c₁`. -/
theorem cellEquiv_two_val {a b : ℕ} (c : DeltaN.Cell ![⦋a⦌, ⦋b⦌]) :
    (DeltaN.cellEquiv ![⦋a⦌, ⦋b⦌] c : ℕ) = c 0 * b + c 1 := by
  rw [DeltaN.cellEquiv_val, Fin.sum_univ_two]
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Fin.reduceRev, Matrix.cons_val_one,
    Matrix.cons_val_zero, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Finset.univ_eq_empty,
    Finset.prod_empty, mul_one, Nat.reduceMod, Finset.univ_unique, Fin.default_eq_zero,
    Finset.prod_singleton, Fin.castLE_zero, Fin.rev_zero, Fin.reduceLast,
    Matrix.cons_val_fin_one]
  exact Nat.add_comm _ _

/-- The numbering of the cells is the lexicographic one: if `p`, over the nerve of the opposite
of `Δ²`, comes from `q`, the structure map carries every edge of `C` over the edge of the cell
`(c₀, c₁)` of `([a], [b])` to an edge of `V` over the edge `ρ` of the point of number
`c₀ b + c₁` of `{*, 1, …, a b}`. -/
theorem exists_app_cellEdge_two {p : C ⟶ NDelta.{u} 2} (h : IsDeltaOfSymmetric q p) {a b : ℕ}
    (c : DeltaN.Cell ![⦋a⦌, ⦋b⦌]) :
    ∃ (t : C ⟶ V) (k : Fin (DeltaN.numCells ![⦋a⦌, ⦋b⦌])), (k : ℕ) = c 0 * b + c 1 ∧
      IsPullback t p q (NDelta.cut.{u} 2) ∧
      ∀ e : C _⦋1⦌, p.app _ e = (NDelta.cellEdge.{u} ![⦋a⦌, ⦋b⦌] c).edge →
        q.app _ (t.app _ e) = (NFin.rho (DeltaN.numCells ![⦋a⦌, ⦋b⦌]) k).edge := by
  obtain ⟨t, sq⟩ := h
  exact ⟨t, DeltaN.cellEquiv _ c, cellEquiv_two_val c, sq,
    fun e he => app_cellEdge_of_isPullback sq _ c e he⟩

open DeltaMonoidalSanity SymmetricMonoidalSanity in
/-- A commutative monoid `M` with two tensor products: the nerve of the category of elements
of the functor sending `I` to the families of elements of `M` indexed by the cells of `I`
comes from the symmetric monoidal infinity-category of `M`, and both of its tensor products
are the multiplication of `M`: the cut functor sends the active maps
`([1], [1]) → ([2], [1])` and `([1], [1]) → ([1], [2])` to the map that folds the two cells,
which multiplies the two entries. -/
theorem isDeltaOfSymmetric_commMonoid_two (M : Type u) [CommMonoid M] :
    IsDeltaOfSymmetric (n := 2) (C := nerve (DeltaN.cut.{u} 2 ⋙ monoidFunctor M).Elements)
        (nerveMap (CategoryOfElements.π (monoidFunctor M)))
        (nerveMap (CategoryOfElements.π (DeltaN.cut.{u} 2 ⋙ monoidFunctor M))) ∧
      (∀ (x : Fin (DeltaN.numCells ![⦋2⦌, ⦋1⦌]) → M)
        (j : Fin (DeltaN.numCells (DeltaN.corolla.{u} 2).shape)),
        (monoidFunctor M).map
            ((DeltaN.cut.{u} 2).map (corollaHom (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋1⦌)).op) x j =
          x (DeltaN.cellEquiv _ (cellPair 0 0)) * x (DeltaN.cellEquiv _ (cellPair 1 0))) ∧
      ∀ (x : Fin (DeltaN.numCells ![⦋1⦌, ⦋2⦌]) → M)
        (j : Fin (DeltaN.numCells (DeltaN.corolla.{u} 2).shape)),
        (monoidFunctor M).map
            ((DeltaN.cut.{u} 2).map (corollaHom (𝟙 ⦋1⦌) (SimplexCategory.δ (1 : Fin 3))).op) x j =
          x (DeltaN.cellEquiv _ (cellPair 0 0)) * x (DeltaN.cellEquiv _ (cellPair 0 1)) :=
  ⟨⟨_, isPullback_nerveMap_elements_precomp (DeltaN.cut.{u} 2) (monoidFunctor M)⟩,
    commMonoid_map_mul_first, commMonoid_map_mul_second⟩

end Numbering

end DeltaOfSymmetricSanity

end InfinityCat
