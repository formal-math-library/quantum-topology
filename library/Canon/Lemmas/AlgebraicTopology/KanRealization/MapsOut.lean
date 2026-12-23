/-
Maps out of a realisation into the realisation of a Kan complex.
-/
import Canon.Lemmas.AlgebraicTopology.KanRealization.Approximation
import Canon.Lemmas.AlgebraicTopology.KanRealization.HomotopyExtension
import Canon.Lemmas.AlgebraicTopology.KanRealization.Product
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import Mathlib.Topology.Homotopy.Basic

/-!
# Maps between realisations are homotopic to realised maps

Let `X` be a Kan complex, `A` a subcomplex of `B` and `f` a map `|B| → |X|` that is the
realisation of a simplicial map `g` on `A`.  Then `f` is homotopic relative to `|A|` to the
realisation of an extension of `g` to `B` (`SSet.exists_hom_homotopicRel`).  The map is made
simplicial cell by cell, and the homotopies are concatenated; on each simplex only finitely many
of them move.

## Main results

* `SSet.simplexMap_injective`: a simplex is determined by its characteristic map.
* `SSet.exists_hom_homotopicRel`: the approximation theorem relative to a subcomplex.
* `SSet.homotopicRel_toTop_map_iff`: two realised maps are homotopic relative to a subcomplex
  exactly when they are the ends of a simplicial homotopy that is constant on it.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet

variable {B X : SSet.{u}}

/-- A simplex is determined by its characteristic map. -/
theorem simplexMap_injective {n : ℕ} : Function.Injective (simplexMap : X _⦋n⦌ → _) :=
  fun _ _ h => simplexMap_injective_of_pos
    (s := ⟨fun _ => 1 / (n + 1 : ℝ), fun _ => by positivity, by simp; field_simp⟩)
    (fun _ => show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity) (DFunLike.congr_fun h _)

/-- A map out of the realisation of `B` is simplicial on the simplex `σ` if its composite with
the characteristic map of `σ` is a characteristic map. -/
def IsSimplicialAt (φ : C(SSet.toTop.obj B, SSet.toTop.obj X)) {n : ℕ} (σ : B _⦋n⦌) : Prop :=
  ∃ s : X _⦋n⦌, ∀ t, φ (simplexMap σ t) = simplexMap s t

/-- A map that is simplicial on a simplex is simplicial on its faces and degeneracies. -/
theorem IsSimplicialAt.map {φ : C(SSet.toTop.obj B, SSet.toTop.obj X)} {m n : ℕ} {σ : B _⦋n⦌}
    (h : IsSimplicialAt φ σ) (f : ⦋m⦌ ⟶ ⦋n⦌) : IsSimplicialAt φ (B.map f.op σ) := by
  obtain ⟨s, hs⟩ := h
  exact ⟨X.map f.op s, fun t => by rw [simplexMap_map, simplexMap_map, hs]⟩

/-- A map that is simplicial on the nondegenerate simplices of dimension below `n` is simplicial
on all simplices of dimension below `n`. -/
theorem isSimplicialAt_of_lt {φ : C(SSet.toTop.obj B, SSet.toTop.obj X)} {n : ℕ}
    (h : ∀ m (y : B.nonDegenerate m), m < n → IsSimplicialAt φ y.1) {m : ℕ} (hm : m < n)
    (σ : B _⦋m⦌) : IsSimplicialAt φ σ := by
  obtain ⟨k, e, he, y, rfl⟩ := B.exists_nonDegenerate σ
  exact (h k y (lt_of_le_of_lt (SimplexCategory.len_le_of_epi e) hm)).map e

/-- A map that is simplicial on every simplex is a realised map. -/
theorem exists_hom_of_isSimplicialAt (φ : C(SSet.toTop.obj B, SSet.toTop.obj X))
    (h : ∀ n (σ : B _⦋n⦌), IsSimplicialAt φ σ) :
    ∃ F : B ⟶ X, (SSet.toTop.map F).hom = φ := by
  choose s hs using h
  let F : B ⟶ X :=
    { app := fun m => TypeCat.ofHom fun σ => s m.unop.len σ
      naturality := fun a b f => by
        ext σ
        refine simplexMap_injective (ContinuousMap.ext fun t => ?_)
        show simplexMap (s b.unop.len (B.map f σ)) t = simplexMap (X.map f (s a.unop.len σ)) t
        rw [← hs, show f = f.unop.op from rfl,
          simplexMap_map (m := b.unop.len) (n := a.unop.len),
          simplexMap_map (m := b.unop.len) (n := a.unop.len), hs] }
  refine ⟨F, ContinuousMap.ext fun x => ?_⟩
  obtain ⟨n, σ, t, rfl⟩ := exists_simplexMap_eq x
  rw [hs n σ t]
  exact toTop_map_simplexMap F σ t

/-- The points of a simplex of a subcomplex lie in its realisation. -/
theorem simplexMap_mem_range {A : B.Subcomplex} {n : ℕ} {σ : B _⦋n⦌}
    (hσ : σ ∈ A.obj (op ⦋n⦌)) (t : _root_.stdSimplex ℝ (Fin (n + 1))) :
    simplexMap σ t ∈ Set.range (SSet.toTop.map A.ι) :=
  ⟨simplexMap (X := A.toSSet) ⟨σ, hσ⟩ t, toTop_map_simplexMap A.ι _ t⟩

/-- The nondegenerate simplex whose interior contains a point of a simplex of a subcomplex lies
in the subcomplex. -/
theorem mem_of_simplexMap_eq {A : B.Subcomplex} {n : ℕ} {σ : B _⦋n⦌}
    (hσ : σ ∈ A.obj (op ⦋n⦌)) (t : _root_.stdSimplex ℝ (Fin (n + 1))) {m : ℕ}
    (y : B.nonDegenerate m) (s : _root_.stdSimplex ℝ (Fin (m + 1))) (hs : ∀ j, 0 < s j)
    (h : simplexMap y.1 s = simplexMap σ t) : y.1 ∈ A.obj (op ⦋m⦌) :=
  (simplexMap_mem_range_toTop_map_iff A y s hs).1 (h ▸ simplexMap_mem_range hσ t)

variable [KanComplex X]

/-- The points that the approximation does not move from the stage `n` on. -/
private def fixedSet (A : B.Subcomplex) (n : ℕ) : Set (SSet.toTop.obj B) :=
  Set.range (SSet.toTop.map A.ι) ∪ {x | cellDim x < n}

/-- One stage of the approximation: a map that is simplicial on `A` and below dimension `n` is
homotopic, fixing these simplices, to one that is also simplicial in dimension `n`. -/
theorem exists_homotopyRel_isSimplicialAt_succ (A : B.Subcomplex) (n : ℕ)
    (φ : C(SSet.toTop.obj B, SSet.toTop.obj X))
    (hA : ∀ m (y : B.nonDegenerate m), y.1 ∈ A.obj (op ⦋m⦌) ∨ m < n → IsSimplicialAt φ y.1) :
    ∃ (φ' : C(SSet.toTop.obj B, SSet.toTop.obj X)) (_ : φ.HomotopyRel φ' (fixedSet A n)),
      ∀ m (y : B.nonDegenerate m), y.1 ∈ A.obj (op ⦋m⦌) ∨ m < n + 1 → IsSimplicialAt φ' y.1 := by
  classical
  -- the new simplices, with the homotopies in them
  have hcell : ∀ y : B.nonDegenerate n, ∃ s : X _⦋n⦌,
      (φ.comp (simplexMap y.1)).HomotopicRel (simplexMap s) {x | ∃ i, x.1 i = 0} := by
    intro y
    have hbd : ∀ (k : ℕ) (σ : (∂Δ[n] : SSet.{u}) _⦋k⦌),
        IsSimplicialAt φ (B.map (stdSimplex.objEquiv σ.1).op y.1) := by
      intro k σ
      have hns : ¬ Function.Surjective (stdSimplex.objEquiv σ.1).toOrderHom := σ.2
      obtain _ | n := n
      · exact absurd (fun a => ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩) hns
      · obtain ⟨i, q, hq⟩ := SimplexCategory.eq_comp_δ_of_not_surjective _ hns
        rw [hq, op_comp, Functor.map_comp_apply]
        exact (isSimplicialAt_of_lt (fun m y h => hA m y (Or.inr h)) (by omega) _).map q
    choose s hs using hbd
    let g : (∂Δ[n] : SSet.{u}) ⟶ X :=
      { app := fun m => TypeCat.ofHom fun σ => s m.unop.len σ
        naturality := fun a b f => by
          ext σ
          refine simplexMap_injective (ContinuousMap.ext fun t => ?_)
          show simplexMap (s b.unop.len ((∂Δ[n] : SSet.{u}).map f σ)) t =
            simplexMap (X.map f (s a.unop.len σ)) t
          rw [← hs, show f = f.unop.op from rfl,
            simplexMap_map (m := b.unop.len) (n := a.unop.len) (X := X), ← hs,
            ← simplexMap_map (m := b.unop.len) (n := a.unop.len) (X := B),
            ← Functor.map_comp_apply, ← op_comp]
          rfl }
    obtain ⟨s', -, hs'⟩ := exists_simplex_homotopicRel g (φ.comp (simplexMap y.1))
      fun {m} σ t => by
        exact (congrArg φ (simplexMap_map (stdSimplex.objEquiv σ.1) y.1 t)).symm.trans (hs m σ t)
    exact ⟨s', hs'⟩
  choose s hs using hcell
  let K := fun y => (hs y).some
  -- the homotopy, which is continuous on the simplices of `A` and of dimension at most `n`
  let Q : SSet.toTop.obj B → Prop := fun x => ∃ (z : B.nonDegenerate n)
    (w : _root_.stdSimplex ℝ (Fin (n + 1))),
      z.1 ∉ A.obj (op ⦋n⦌) ∧ (∀ j, 0 < w j) ∧ simplexMap z.1 w = x
  let H : unitInterval × SSet.toTop.obj B → SSet.toTop.obj X := fun p =>
    if h : Q p.2 then K h.choose (p.1, h.choose_spec.choose) else φ p.2
  have hfix : ∀ (r : unitInterval) x, x ∈ fixedSet A n → H (r, x) = φ x := by
    intro r x hx
    refine dif_neg fun ⟨z, w, hz, hw, hzw⟩ => ?_
    rcases hx with ⟨a, rfl⟩ | hx
    · obtain ⟨m, σ, v, rfl⟩ := exists_simplexMap_eq a
      exact hz (mem_of_simplexMap_eq σ.2 v z w hw (hzw.trans (toTop_map_simplexMap A.ι σ v)))
    · exact (ne_of_lt hx) ((congrArg cellDim hzw).symm.trans (cellDim_simplexMap z w hw))
  have hint : ∀ (r : unitInterval) (z : B.nonDegenerate n)
      (w : _root_.stdSimplex ℝ (Fin (n + 1))),
      z.1 ∉ A.obj (op ⦋n⦌) → H (r, simplexMap z.1 w) = K z (r, w) := by
    intro r z w hz
    by_cases hw : ∀ j, 0 < w j
    · have h : Q (simplexMap z.1 w) := ⟨z, w, hz, hw, rfl⟩
      obtain ⟨-, hw', hzw'⟩ := h.choose_spec.choose_spec
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (eq_of_heq
        (Sigma.mk.inj_iff.1 (eq_of_simplexMap_eq _ z _ w hw' hw hzw')).2)
      refine (dif_pos h).trans ?_
      change h.choose = z at e1
      change h.choose_spec.choose = w at e2
      exact congrArg₂ (fun a b => K a (r, b)) e1 e2
    · push Not at hw
      obtain ⟨j, hj⟩ := hw
      have hj0 : w j = 0 := le_antisymm hj (_root_.stdSimplex.zero_le w j)
      rw [hfix r _ (Or.inr (cellDim_simplexMap_lt z.1 w ⟨j, hj0⟩))]
      exact ((K z).eq_fst r ⟨j, hj0⟩).symm
  let C : B.Subcomplex := A ⊔ B.skeleton (n + 1)
  have hC : ∀ m (σ : B.nonDegenerate m), σ.1 ∈ C.obj (op ⦋m⦌) →
      σ.1 ∈ A.obj (op ⦋m⦌) ∨ m < n + 1 := fun m σ h =>
    h.imp id (B.mem_skeleton_obj_iff_of_nonDegenerate σ (n + 1)).1
  have hH : Continuous fun p : SSet.toTop.obj C.toSSet × unitInterval =>
      H (p.2, SSet.toTop.map C.ι p.1) := by
    refine continuous_prod_iff_simplexMap.2 fun m σ => ?_
    have hσ : σ.1.1 ∈ B.nonDegenerate m := (C.mem_nonDegenerate_iff σ.1).1 σ.2
    simp only [toTop_map_simplexMap]
    rcases hC m ⟨σ.1.1, hσ⟩ σ.1.2 with hm | hm
    · exact (φ.continuous.comp ((simplexMap σ.1.1).continuous.comp continuous_fst)).congr
        fun p => (hfix p.2 _ (Or.inl (simplexMap_mem_range hm p.1))).symm
    · obtain hm | rfl := (Nat.lt_succ_iff.1 hm).lt_or_eq
      · exact (φ.continuous.comp ((simplexMap σ.1.1).continuous.comp continuous_fst)).congr
          fun p => (hfix p.2 _ (Or.inr (lt_of_le_of_lt (cellDim_simplexMap_le _ _) hm))).symm
      · by_cases hA' : σ.1.1 ∈ A.obj (op ⦋m⦌)
        · exact (φ.continuous.comp ((simplexMap σ.1.1).continuous.comp continuous_fst)).congr
            fun p => (hfix p.2 _ (Or.inl (simplexMap_mem_range hA' p.1))).symm
        · exact ((K ⟨σ.1.1, hσ⟩).continuous.comp continuous_swap).congr
            fun p => (hint p.2 ⟨σ.1.1, hσ⟩ p.1 hA').symm
  obtain ⟨G, hG0, hG⟩ := exists_homotopy_extend C φ
    ⟨fun p => H (p.1, SSet.toTop.map C.ι p.2), hH.comp continuous_swap⟩ fun a => by
      show (if h : Q (SSet.toTop.map C.ι a) then
          K h.choose ((0 : unitInterval), h.choose_spec.choose)
        else φ (SSet.toTop.map C.ι a)) = _
      split_ifs with h
      · exact ((K _).apply_zero _).trans (congrArg φ h.choose_spec.choose_spec.2.2)
      · rfl
  replace hG : ∀ r a, G (r, SSet.toTop.map C.ι a) = H (r, SSet.toTop.map C.ι a) :=
    fun r a => hG (r, a)
  have hGH : ∀ r m (σ : B _⦋m⦌) w, σ ∈ C.obj (op ⦋m⦌) →
      G (r, simplexMap σ w) = H (r, simplexMap σ w) := by
    intro r m σ w hσ
    have := hG r (simplexMap (X := C.toSSet) ⟨σ, hσ⟩ w)
    rw [show simplexMap σ w = SSet.toTop.map C.ι (simplexMap (X := C.toSSet) ⟨σ, hσ⟩ w) from
      (toTop_map_simplexMap C.ι (show C.toSSet _⦋m⦌ from ⟨σ, hσ⟩) w).symm]
    exact this
  have hfixG : ∀ r x, x ∈ fixedSet A n → G (r, x) = φ x := by
    intro r x hx
    have hxC : x ∈ Set.range (SSet.toTop.map C.ι) := by
      rcases hx with ⟨a, rfl⟩ | hx
      · obtain ⟨m, σ, w, rfl⟩ := exists_simplexMap_eq a
        rw [toTop_map_simplexMap]
        exact simplexMap_mem_range (Or.inl σ.2) _
      · obtain ⟨z, w, -, hzw⟩ := exists_cell x
        exact hzw.subst (motive := fun q => q ∈ Set.range (SSet.toTop.map C.ι))
          (simplexMap_mem_range (Or.inr (B.mem_skeleton _ (Nat.lt_succ_of_lt hx))) w)
    obtain ⟨c, rfl⟩ := hxC
    exact (hG r c).trans (hfix r _ hx)
  refine ⟨G.comp ⟨fun x => (1, x), by fun_prop⟩,
    { toFun := G, map_zero_left := hG0, map_one_left := fun x => rfl
      prop' := fun r x hx => hfixG r x hx }, fun m z hz => ?_⟩
  rcases hz with hz | hz
  · obtain ⟨s', hs'⟩ := hA m z (Or.inl hz)
    exact ⟨s', fun w => (hfixG 1 _ (Or.inl (simplexMap_mem_range hz w))).trans (hs' w)⟩
  · obtain hm | rfl := (Nat.lt_succ_iff.1 hz).lt_or_eq
    · obtain ⟨s', hs'⟩ := hA m z (Or.inr hm)
      exact ⟨s', fun w =>
        (hfixG 1 _ (Or.inr (lt_of_le_of_lt (cellDim_simplexMap_le _ _) hm))).trans (hs' w)⟩
    · by_cases hA' : z.1 ∈ A.obj (op ⦋m⦌)
      · obtain ⟨s', hs'⟩ := hA m z (Or.inl hA')
        exact ⟨s', fun w => (hfixG 1 _ (Or.inl (simplexMap_mem_range hA' w))).trans (hs' w)⟩
      · exact ⟨s z, fun w => (hGH 1 m z.1 w (Or.inr (B.mem_skeleton _ (Nat.lt_succ_self m)))).trans
          ((hint 1 z w hA').trans ((K z).apply_one w))⟩

/-- The concatenation of `m` homotopies, from the stage `k` on. -/
private def telescope {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {φ : ℕ → C(Y, Z)}
    (H : ∀ n, (φ n).Homotopy (φ (n + 1))) (m : ℕ) : (k : ℕ) → Σ e, (φ k).Homotopy e :=
  Nat.rec (fun k => ⟨φ k, .refl _⟩) (fun _ T k => ⟨(T (k + 1)).1, (H k).trans (T (k + 1)).2⟩) m

/-- A telescope of `m` homotopies from the stage `k` ends at the stage `k + m`. -/
private theorem telescope_fst {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {φ : ℕ → C(Y, Z)} (H : ∀ n, (φ n).Homotopy (φ (n + 1))) (m k : ℕ) :
    (telescope H m k).1 = φ (k + m) := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih => exact (ih (k + 1)).trans (congrArg φ (by omega))

/-- The value of a telescope at a point that the homotopies do not move from the stage `k` on. -/
private theorem telescope_of_fixed {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {φ : ℕ → C(Y, Z)} (H : ∀ n, (φ n).Homotopy (φ (n + 1))) {x : Y} (m k : ℕ)
    (h : ∀ n, k ≤ n → ∀ r, H n (r, x) = φ n x) (r : unitInterval) :
    (telescope H m k).2 (r, x) = φ k x := by
  induction m generalizing k r with
  | zero => rfl
  | succ m ih =>
    have hk : φ (k + 1) x = φ k x := by rw [← (H k).apply_one x, h k le_rfl 1]
    show ((H k).trans _) (r, x) = _
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs with hr
    · exact h k le_rfl _
    · exact (ih (k + 1) (fun n hn => h n (by omega)) _).trans hk

/-- A telescope does not change at a point that the later homotopies do not move. -/
private theorem telescope_stable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {φ : ℕ → C(Y, Z)} (H : ∀ n, (φ n).Homotopy (φ (n + 1))) {x : Y} (d m k : ℕ)
    (h : ∀ n, k + d ≤ n → ∀ r, H n (r, x) = φ n x) (hd : d ≤ m) (r : unitInterval) :
    (telescope H m k).2 (r, x) = (telescope H d k).2 (r, x) := by
  induction d generalizing m k r with
  | zero =>
    rw [telescope_of_fixed H m k (fun n hn => h n (by omega))]
    rfl
  | succ d ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := m) (by omega)
    show ((H k).trans _) (r, x) = ((H k).trans _) (r, x)
    rw [ContinuousMap.Homotopy.trans_apply, ContinuousMap.Homotopy.trans_apply]
    split_ifs with hr
    · rfl
    · exact ih m (k + 1) (fun n hn => h n (by omega)) (by omega) _

/-- **Simplicial approximation into a Kan complex, relative to a subcomplex.** A map `|B| → |X|`
that is a realised map on `|A|` is homotopic relative to `|A|` to a realised map that extends
it. -/
theorem exists_hom_homotopicRel (A : B.Subcomplex) (g : A.toSSet ⟶ X)
    (f : C(SSet.toTop.obj B, SSet.toTop.obj X))
    (hf : ∀ a, f (SSet.toTop.map A.ι a) = SSet.toTop.map g a) :
    ∃ h : B ⟶ X, A.ι ≫ h = g ∧
      f.HomotopicRel (SSet.toTop.map h).hom (Set.range (SSet.toTop.map A.ι)) := by
  classical
  -- the stages
  let P : ℕ → C(SSet.toTop.obj B, SSet.toTop.obj X) → Prop := fun n φ =>
    ∀ m (y : B.nonDegenerate m), y.1 ∈ A.obj (op ⦋m⦌) ∨ m < n → IsSimplicialAt φ y.1
  have h0 : P 0 f := by
    rintro m y (hy | hy)
    · refine ⟨g.app _ ⟨y.1, hy⟩, fun t => ?_⟩
      exact ((congrArg f (toTop_map_simplexMap A.ι (n := m) ⟨y.1, hy⟩ t).symm).trans
        (hf _)).trans (toTop_map_simplexMap g (n := m) _ t)
    · exact absurd hy (Nat.not_lt_zero m)
  choose next Hnext hnext using fun (n : ℕ) (φ : {φ // P n φ}) =>
    exists_homotopyRel_isSimplicialAt_succ A n φ.1 φ.2
  let stage : ∀ n, {φ // P n φ} := fun n =>
    Nat.rec ⟨f, h0⟩ (fun n φ => ⟨next n φ, hnext n φ⟩) n
  let φ := fun n => (stage n).1
  let H : ∀ n, (φ n).Homotopy (φ (n + 1)) := fun n => (Hnext n (stage n)).toHomotopy
  have hfix : ∀ x n, cellDim x < n → ∀ k, n ≤ k → ∀ r, H k (r, x) = φ k x := fun x n hx k hk r =>
    (Hnext k (stage k)).eq_fst r (Or.inr (lt_of_lt_of_le hx hk))
  have hfixA : ∀ x, x ∈ Set.range (SSet.toTop.map A.ι) → ∀ k r, H k (r, x) = φ k x :=
    fun x hx k r => (Hnext k (stage k)).eq_fst r (Or.inl hx)
  let T : unitInterval × SSet.toTop.obj B → SSet.toTop.obj X := fun p =>
    (telescope H (cellDim p.2 + 1) 0).2 p
  have hT : ∀ (r : unitInterval) x n, cellDim x < n →
      T (r, x) = (telescope H n 0).2 (r, x) := fun r x n hx =>
    (telescope_stable H (cellDim x + 1) n 0
      (fun k hk => hfix x _ (Nat.lt_succ_self _) k (by omega)) hx r).symm
  have hT0 : ∀ x, T (0, x) = f x := fun x => ContinuousMap.Homotopy.apply_zero _ x
  have hψA : ∀ r x, x ∈ Set.range (SSet.toTop.map A.ι) → T (r, x) = f x := fun r x hx =>
    telescope_of_fixed H _ 0 (fun k _ => hfixA x hx k) r
  clear_value T
  have hcont : Continuous T := by
    have : Continuous fun p : SSet.toTop.obj B × unitInterval => T (p.2, p.1) :=
      continuous_prod_iff_simplexMap.2 fun n σ =>
        (((telescope H (n + 1) 0).2.continuous.comp
          (continuous_snd.prodMk ((simplexMap σ.1).continuous.comp continuous_fst)))).congr
          fun p => (hT _ _ _ (Nat.lt_succ_of_le (cellDim_simplexMap_le _ _))).symm
    exact this.comp continuous_swap
  have hend := telescope_fst H
  let ψ : C(SSet.toTop.obj B, SSet.toTop.obj X) :=
    ⟨fun x => T (1, x), hcont.comp (continuous_const.prodMk continuous_id)⟩
  have hψ : ∀ n x, cellDim x < n → ψ x = φ n x := fun n x hx => by
    show T (1, x) = _
    rw [hT 1 x n hx, ContinuousMap.Homotopy.apply_one, hend, zero_add]
  have hψs : ∀ n (σ : B _⦋n⦌), IsSimplicialAt ψ σ := by
    intro n σ
    obtain ⟨s, hs⟩ := isSimplicialAt_of_lt
      (fun m y h => (stage (n + 1)).2 m y (Or.inr h)) (Nat.lt_succ_self n) σ
    exact ⟨s, fun t => (hψ _ _ (Nat.lt_succ_of_le (cellDim_simplexMap_le σ t))).trans (hs t)⟩
  obtain ⟨h, hh⟩ := exists_hom_of_isSimplicialAt ψ hψs
  refine ⟨h, ?_, ?_⟩
  · refine NatTrans.ext (funext fun m => ?_)
    obtain ⟨⟨m⟩⟩ := m
    refine ConcreteCategory.hom_ext _ _ fun σ =>
      simplexMap_injective (ContinuousMap.ext fun t => ?_)
    show simplexMap (h.app (op ⦋m⦌) σ.1) t = simplexMap (g.app (op ⦋m⦌) σ) t
    exact ((toTop_map_simplexMap h σ.1 t).symm.trans (DFunLike.congr_fun hh _)).trans
      (((hψA 1 _ (simplexMap_mem_range σ.2 t)).trans
        (congrArg f (toTop_map_simplexMap A.ι σ t).symm)).trans
          ((hf _).trans (toTop_map_simplexMap g σ t)))
  · exact ⟨{ toFun := T, continuous_toFun := hcont
             map_zero_left := hT0
             map_one_left := fun x => by rw [hh]; rfl
             prop' := fun r x hx => hψA r x hx }⟩

/-- The realisation of the cylinder `B ⊗ Δ[1]` is the cylinder on the realisation. -/
def cylinderHomeomorph (B : SSet.{u}) :
    SSet.toTop.obj (B ⊗ Δ[1] : SSet.{u}) ≃ₜ unitInterval × SSet.toTop.obj B :=
  (prodHomeomorph B 1).trans (((Homeomorph.refl _).prodCongr
    ((SimplexCategory.toTopHomeo ⦋1⦌).trans stdSimplexHomeomorphUnitInterval)).trans
      (Homeomorph.prodComm _ _))

/-- The coordinate along `|B|` of the cylinder is the realised projection. -/
theorem cylinderHomeomorph_snd (z : SSet.toTop.obj (B ⊗ Δ[1] : SSet.{u})) :
    (cylinderHomeomorph B z).2 = SSet.toTop.map (fst B Δ[1]) z :=
  congrArg Prod.fst (prodHomeomorph_apply B 1 z)

/-- The cylinder coordinates are natural. -/
theorem cylinderHomeomorph_whiskerRight {B' : SSet.{u}} (φ : B' ⟶ B)
    (w : SSet.toTop.obj (B' ⊗ Δ[1] : SSet.{u})) :
    cylinderHomeomorph B (SSet.toTop.map (φ ▷ Δ[1]) w) =
      ((cylinderHomeomorph B' w).1, SSet.toTop.map φ (cylinderHomeomorph B' w).2) := by
  have hs : SSet.toTop.map (snd B Δ[1]) (SSet.toTop.map (φ ▷ Δ[1]) w) =
      SSet.toTop.map (snd B' Δ[1]) w := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, whiskerRight_snd]
  refine Prod.ext ?_ ?_
  · exact congrArg (fun p => stdSimplexHomeomorphUnitInterval (SimplexCategory.toTopHomeo ⦋1⦌ p))
      (((congrArg Prod.snd (prodHomeomorph_apply B 1 _)).trans hs).trans
        (congrArg Prod.snd (prodHomeomorph_apply B' 1 w)).symm)
  · rw [cylinderHomeomorph_snd, cylinderHomeomorph_snd, ← ConcreteCategory.comp_apply,
      ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← Functor.map_comp, whiskerRight_fst]

/-- The coordinates of a point of a simplex of the cylinder whose second entry is a vertex. -/
theorem cylinderHomeomorph_simplexMap {n : ℕ} (z : (B ⊗ Δ[1] : SSet.{u}) _⦋n⦌) (i : Fin 2)
    (hi : ∀ k, stdSimplex.asOrderHom z.2 k = i) (t : _root_.stdSimplex ℝ (Fin (n + 1))) :
    cylinderHomeomorph B (simplexMap z t) =
      (if i = 0 then 0 else 1, simplexMap z.1 t) := by
  refine Prod.ext ?_ ((cylinderHomeomorph_snd _).trans (toTop_map_simplexMap _ z t))
  refine (congrArg (fun p => stdSimplexHomeomorphUnitInterval (SimplexCategory.toTopHomeo ⦋1⦌ p))
    (congrArg Prod.snd (prodHomeomorph_apply B 1 (simplexMap z t)))).trans ?_
  refine (congrArg stdSimplexHomeomorphUnitInterval
    ((congrArg _ (toTop_map_simplexMap (snd B Δ[1]) z t)).trans
      (toTopHomeo_simplexMap z.2 t))).trans ?_
  refine Subtype.ext ?_
  show _root_.stdSimplex.map (stdSimplex.objEquiv z.2) t (1 : Fin 2) = _
  rw [show ⇑(stdSimplex.objEquiv z.2) = fun _ => i from funext hi, _root_.stdSimplex.map_coe,
    FunOnFinite.linearMap_apply_apply]
  fin_cases i <;> simp [_root_.stdSimplex.sum_eq_one]

/-- Two realised maps are homotopic relative to the realisation of a subcomplex exactly when
they are the ends of a simplicial homotopy that is constant on the subcomplex. -/
theorem homotopicRel_toTop_map_iff (A : B.Subcomplex) (φ ψ : B ⟶ X) :
    (SSet.toTop.map φ).hom.HomotopicRel (SSet.toTop.map ψ).hom
        (Set.range (SSet.toTop.map A.ι)) ↔
      ∃ K : B ⊗ Δ[1] ⟶ X, ι₀ ≫ K = φ ∧ ι₁ ≫ K = ψ ∧
        A.ι ▷ Δ[1] ≫ K = fst _ _ ≫ A.ι ≫ φ := by
  classical
  let e := cylinderHomeomorph B
  constructor
  · rintro ⟨H⟩
    let f : C(SSet.toTop.obj (B ⊗ Δ[1] : SSet.{u}), SSet.toTop.obj X) :=
      ⟨fun z => H (e z), H.continuous.comp e.continuous⟩
    -- the values of `f` on the two ends and over the subcomplex
    have hA' : ∀ n (z : (B ⊗ Δ[1] : SSet.{u}) _⦋n⦌), z.1 ∈ A.obj (op ⦋n⦌) → ∀ t,
        f (simplexMap z t) = simplexMap (φ.app _ z.1) t := by
      intro n z hz t
      have h2 : (e (simplexMap z t)).2 = simplexMap z.1 t :=
        (cylinderHomeomorph_snd _).trans (toTop_map_simplexMap _ z t)
      refine (H.eq_fst (e (simplexMap z t)).1 (x := (e (simplexMap z t)).2) ?_).trans ?_
      · rw [h2]
        exact simplexMap_mem_range hz t
      · exact (congrArg _ h2).trans (toTop_map_simplexMap φ z.1 t)
    have hend : ∀ n (z : (B ⊗ Δ[1] : SSet.{u}) _⦋n⦌) (i : Fin 2),
        (∀ k, stdSimplex.asOrderHom z.2 k = i) → ∀ t,
          f (simplexMap z t) = simplexMap ((if i = 0 then φ else ψ).app _ z.1) t := by
      intro n z i hi t
      show H (e (simplexMap z t)) = _
      rw [show e (simplexMap z t) = _ from cylinderHomeomorph_simplexMap z i hi t]
      split_ifs with h
      · exact (H.apply_zero _).trans (toTop_map_simplexMap φ z.1 t)
      · exact (H.apply_one _).trans (toTop_map_simplexMap ψ z.1 t)
    let C : (B ⊗ Δ[1] : SSet.{u}).Subcomplex := A.unionProd ∂Δ[1]
    have hconst : ∀ n (x : Δ[1] _⦋n⦌), x ∈ (∂Δ[1] : Δ[1].Subcomplex).obj (op ⦋n⦌) →
        ∃ i : Fin 2, ∀ k, stdSimplex.asOrderHom x k = i := by
      intro n x hx
      obtain ⟨j, hj⟩ := (mem_boundary_iff_notMem_range x).1 hx
      refine ⟨1 - j, fun k => ?_⟩
      have hk : stdSimplex.asOrderHom x k ≠ j := fun h => hj ⟨k, h⟩
      revert hk
      generalize stdSimplex.asOrderHom x k = a
      clear hj
      revert a j
      decide
    obtain ⟨g, hg⟩ := exists_hom_of_isSimplicialAt (f.comp (SSet.toTop.map C.ι).hom) fun n σ => by
      have hσ : f.comp (SSet.toTop.map C.ι).hom ∘ simplexMap σ = f ∘ simplexMap σ.1 :=
        funext fun t => congrArg f (toTop_map_simplexMap C.ι σ t)
      rcases (Subcomplex.mem_unionProd_iff A ∂Δ[1] σ.1).1 σ.2 with h | h
      · obtain ⟨i, hi⟩ := hconst n σ.1.2 h
        exact ⟨_, fun t => (congrFun hσ t).trans (hend n σ.1 i hi t)⟩
      · exact ⟨_, fun t => (congrFun hσ t).trans (hA' n σ.1 h t)⟩
    obtain ⟨K, hK, -⟩ := exists_hom_homotopicRel C g f fun a => (DFunLike.congr_fun hg a).symm
    have hKf : ∀ n (z : (B ⊗ Δ[1] : SSet.{u}) _⦋n⦌), z ∈ C.obj (op ⦋n⦌) → ∀ t,
        simplexMap (K.app _ z) t = f (simplexMap z t) := by
      intro n z hz t
      refine ((congrArg (fun k => simplexMap (k.app _ (⟨z, hz⟩ : C.toSSet _⦋n⦌)) t) hK).trans
        ((toTop_map_simplexMap g _ t).symm.trans (DFunLike.congr_fun hg _))).trans
          (congrArg f (toTop_map_simplexMap C.ι (⟨z, hz⟩ : C.toSSet _⦋n⦌) t))
    refine ⟨K, ?_, ?_, ?_⟩ <;>
      refine NatTrans.ext (funext fun m => ?_) <;> obtain ⟨⟨m⟩⟩ := m <;>
      refine ConcreteCategory.hom_ext _ _ fun σ =>
        simplexMap_injective (ContinuousMap.ext fun t => ?_)
    · exact (hKf m (ι₀.app _ σ) ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
        ((mem_boundary_iff_notMem_range _).2 ⟨1, by rintro ⟨k, hk⟩; cases hk⟩))) t).trans
        (hend m _ 0 (fun k => rfl) t)
    · exact (hKf m (ι₁.app _ σ) ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
        ((mem_boundary_iff_notMem_range _).2 ⟨0, by rintro ⟨k, hk⟩; cases hk⟩))) t).trans
        (hend m _ 1 (fun k => rfl) t)
    · exact (hKf m ((A.ι ▷ Δ[1]).app _ σ) ((Subcomplex.mem_unionProd_iff _ _ _).2
        (Or.inr σ.1.2)) t).trans (hA' m _ σ.1.2 t)
  · rintro ⟨K, h0, h1, hKA⟩
    have hbot : ∀ (i : Fin 2) (ι' : B ⟶ B ⊗ Δ[1]),
        (∀ n (σ : B _⦋n⦌), (ι'.app _ σ).1 = σ ∧
          ∀ k, stdSimplex.asOrderHom (ι'.app _ σ).2 k = i) →
        ∀ x, e.symm (if i = 0 then 0 else 1, x) = SSet.toTop.map ι' x := by
      intro i ι' hι x
      obtain ⟨n, σ, t, rfl⟩ := exists_simplexMap_eq x
      rw [toTop_map_simplexMap, Homeomorph.symm_apply_eq,
        show e (simplexMap (ι'.app _ σ) t) = _ from
          cylinderHomeomorph_simplexMap _ i (hι n σ).2 t, (hι n σ).1]
    refine ⟨{ toFun := fun p => SSet.toTop.map K (e.symm p),
              continuous_toFun := (SSet.toTop.map K).hom.continuous.comp e.symm.continuous,
              map_zero_left := fun x => ?_, map_one_left := fun x => ?_, prop' := ?_ }⟩
    · rw [show e.symm ((0 : unitInterval), x) = SSet.toTop.map ι₀ x from
          hbot 0 ι₀ (fun n σ => ⟨rfl, fun k => rfl⟩) x,
        ← ConcreteCategory.comp_apply, ← Functor.map_comp, h0]
    · rw [show e.symm ((1 : unitInterval), x) = SSet.toTop.map ι₁ x from
          hbot 1 ι₁ (fun n σ => ⟨rfl, fun k => rfl⟩) x,
        ← ConcreteCategory.comp_apply, ← Functor.map_comp, h1]
    · rintro r x ⟨a, rfl⟩
      show SSet.toTop.map K (e.symm (r, SSet.toTop.map A.ι a)) =
        SSet.toTop.map φ (SSet.toTop.map A.ι a)
      obtain ⟨w, hw⟩ := (cylinderHomeomorph A.toSSet).surjective (r, a)
      have ha : SSet.toTop.map (fst A.toSSet Δ[1]) w = a :=
        (cylinderHomeomorph_snd w).symm.trans (congrArg Prod.snd hw)
      have h : e (SSet.toTop.map (A.ι ▷ Δ[1]) w) = (r, SSet.toTop.map A.ι a) := by
        rw [cylinderHomeomorph_whiskerRight, hw]
      rw [← Homeomorph.eq_symm_apply] at h
      rw [← h, ← ConcreteCategory.comp_apply, ← Functor.map_comp, hKA, ← ha,
        ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
        ← Functor.map_comp]

end SSet
