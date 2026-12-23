import Canon.Bordism.Higher.EmptyBordism
import Canon.Lemmas.Bordism.Higher.Cup
import Canon.Lemmas.Bordism.Higher.IntSimplex
import Canon.Lemmas.HigherCat.LoopingContraction

/-!
# Bordisms with empty faces are cells of the loopings at the empty bordism

The empty tuples of bordisms carry their intervals only, and moving all intervals towards the
unit interval contracts them to the empty tuple with unit intervals, compatibly with all
structure maps. So a bordism of multi-index `(1, …, 1, K)`, with `k` entries `1`, whose faces in
the first `k` directions have no points is the cell under a point of the `k`-fold looping of the
bordisms at the empty bordism.

A closed bounded submanifold of `ℝ^r`, held at height `0` between two intervals in each of the
first `l` directions and times an open segment in the last, is such a bordism.

## Main definitions and results

* `HigherBord.PBordGamma.emptyContraction n d`: the contraction of the empty tuples.
* `HigherBord.PBordGamma.exists_toCell_eq_of_faces_eq_empty`: a bordism with empty faces is a
  cell of the looping.
* `HigherBord.PBordGamma.exists_toCell_eq_of_isSubmanifold`: the submanifolds as such cells.
-/

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace
open scoped ContDiff

namespace HigherBord

/-- Moving towards the unit interval leaves the unit interval where it is. -/
theorem IntSimplex.contract_const {k l : ℕ} (c : Fin (l + 1) → ℝ) :
    (IntSimplex.const k l 0 1 zero_lt_one).contract c = IntSimplex.const k l 0 1 zero_lt_one := by
  refine IntSimplex.ext (funext fun j => funext fun s => ?_) (funext fun j => funext fun s => ?_)
  · show (1 - Real.smoothTransition (ExtSimplex.affine c s)) * (0 : ℝ) = 0
    ring
  · show (1 - Real.smoothTransition (ExtSimplex.affine c s)) * (1 : ℝ) +
      Real.smoothTransition (ExtSimplex.affine c s) = 1
    ring

/-- The empty tuples contract to the empty tuple with unit intervals, by moving all intervals
towards the unit interval. -/
noncomputable def PBordGamma.emptyContraction (n d : ℕ) :
    Contraction ((PBordGamma n d).obj (0 : ℕ)) (PBordGamma.empty n d 0) where
  homotopy M :=
    { app := fun L => TypeCat.ofHom fun p =>
        ⟨(fun i => IntSimplex.contract
            (fun j => (((SSet.stdSimplex.objEquiv p.1).toOrderHom j : ℕ) : ℝ)) (p.2.1.1 i),
          fun β => β.elim0), ⟨0, fun β => β.elim0⟩, fun β => β.elim0⟩
      naturality := fun L L' f => by
        ext p : 3
        refine Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun β : Fin 0 => β.elim0))
        exact (IntSimplex.contract_spatial f.unop.toOrderHom
          (fun j => (((SSet.stdSimplex.objEquiv p.1).toOrderHom j : ℕ) : ℝ)) (p.2.1.1 i)).symm }
  naturality φ := by
    ext L p
    exact Subtype.ext (Prod.ext rfl (funext fun β : Fin 0 => β.elim0))
  incl_zero M := by
    ext L p
    exact Subtype.ext (Prod.ext
      (funext fun i => IntSimplex.contract_eq_self
        (c := fun j =>
          (((SSet.stdSimplex.objEquiv ((pathSpace.incl _ 0).app L p).1).toOrderHom j : ℕ) : ℝ))
        (fun _ => Nat.cast_zero) (p.1.1 i))
      (funext fun β : Fin 0 => β.elim0))
  incl_one M := by
    ext L p
    exact Subtype.ext (Prod.ext
      (funext fun i => IntSimplex.contract_eq_unit
        (c := fun j =>
          (((SSet.stdSimplex.objEquiv ((pathSpace.incl _ 1).app L p).1).toOrderHom j : ℕ) : ℝ))
        (fun _ => Nat.cast_one) (p.1.1 i))
      (funext fun β : Fin 0 => β.elim0))
  base M := by
    ext L p
    exact Subtype.ext (Prod.ext (funext fun i => IntSimplex.contract_const _)
      (funext fun β : Fin 0 => β.elim0))

/-- A bordism of multi-index `(1, …, 1, K)`, with `k` entries `1`, whose faces in the first `k`
directions have no points is the cell under a point of the `k`-fold looping at the empty
bordism. -/
theorem PBordGamma.exists_toCell_eq_of_faces_eq_empty (n : ℕ) {m : ℕ} (k : ℕ)
    (K : Fin m → SimplexCategory)
    (p : (((PBordGamma n (m + k)).obj (1 : ℕ)).obj (op (loopIndex k K))) _⦋0⦌)
    (hp : ∀ (L : Fin (m + k) → SimplexCategory) (φ : L ⟶ loopIndex k K) (i : Fin (m + k)),
      (i : ℕ) < k → (∀ a b, (φ i).toOrderHom a = (φ i).toOrderHom b) →
        ((((PBordGamma n (m + k)).obj (1 : ℕ)).map φ.op).app (op ⦋0⦌) p).1.2 0 = ∅) :
    ∃ y : ((iteratedLooping k ((PBordGamma n (m + k)).obj (1 : ℕ))
        (gammaBase (PBordGamma n (m + k)) (PBordGamma.empty n (m + k) 0) (1 : ℕ))).obj
          (op K)) _⦋0⦌,
      (iteratedLooping.toCell k ((PBordGamma n (m + k)).obj (1 : ℕ))
        (gammaBase (PBordGamma n (m + k)) (PBordGamma.empty n (m + k) 0) (1 : ℕ)) K).app
          (op ⦋0⦌) y = p := by
  refine exists_toCell_eq_of_haveSameFaces k
    ((PBordGamma n (m + k)).map (SegalGamma.unitHom (1 : ℕ)))
    (PBordGamma.emptyContraction n (m + k)) rfl K p
    ⟨(p.1.1, fun β => β.elim0), ⟨0, fun β => β.elim0⟩, fun β => β.elim0⟩ ?_
  intro L φ i hi hφ
  refine Subtype.ext (Prod.ext rfl (funext fun β => ?_))
  obtain rfl : β = 0 := Subsingleton.elim (α := Fin 1) _ _
  refine (hp L φ i hi hφ).trans (Eq.symm (Set.eq_empty_iff_forall_notMem.2 ?_))
  rintro z ⟨hz, -⟩
  obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 hz
  exact β.elim0

/-- Two intervals on either side of `0`, the first one standing for all indices but the last:
`[-2, -1]` for the index `0` and `[1, 2]` for the others. -/
def IntSimplex.gap (k l : ℕ) : IntSimplex k l where
  a j _ := if j = 0 then -2 else 1
  b j _ := if j = 0 then -1 else 2
  smooth_a _ := ExtSimplex.isSmooth_const _
  smooth_b _ := ExtSimplex.isSmooth_const _
  lt j _ := by split_ifs <;> norm_num
  a_mono i j h _ := by
    by_cases hj : j = 0
    · subst hj
      rw [le_antisymm h (Fin.zero_le i)]
    · rw [if_neg hj]
      split_ifs <;> norm_num
  b_mono i j h _ := by
    by_cases hj : j = 0
    · subst hj
      rw [le_antisymm h (Fin.zero_le i)]
    · rw [if_neg hj]
      split_ifs <;> norm_num

/-- The multi-index `(1, …, 1, K)` has the length `1` at its first `k` places. -/
theorem len_loopIndex_of_lt :
    ∀ (k : ℕ) {n : ℕ} (K : Fin n → SimplexCategory) (i : Fin (n + k)),
      (i : ℕ) < k → (loopIndex k K i).len = 1
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ + 1, _, _, ⟨0, _⟩, _ => rfl
  | k + 1, _, K, ⟨v + 1, hv⟩, hi =>
      len_loopIndex_of_lt k K ⟨v, Nat.lt_of_succ_lt_succ hv⟩ (Nat.lt_of_succ_lt_succ hi)

/-- The multi-index `(1, …, 1, K)` continues with `K`. -/
theorem loopIndex_addNat :
    ∀ (k : ℕ) {n : ℕ} (K : Fin n → SimplexCategory) (j : Fin n),
      loopIndex k K (Fin.addNat j k) = K j
  | 0, _, _, _ => rfl
  | k + 1, _, K, j => loopIndex_addNat k K j

/-- A closed bounded submanifold `S` of `ℝ^r`, held at height `0` between two intervals in each of
the first `l` directions and times the open segment from `-2` to `-1` in the last, is the cell
under an object of the `l`-fold looping at the empty bordism. -/
theorem PBordGamma.exists_toCell_eq_of_isSubmanifold {r k n : ℕ} (l : ℕ) (hn : n = 1 + k)
    {S : Set (Fin r → ℝ)} (hS : IsSubmanifold k S) (hc : IsClosed S)
    (hb : Bornology.IsBounded S) :
    ∃ y : (iteratedLooping l ((PBordGamma n (1 + l)).obj (1 : ℕ))
        (gammaBase (PBordGamma n (1 + l)) (PBordGamma.empty n (1 + l) 0) (1 : ℕ))).Obj,
      let p := (iteratedLooping.toCell l ((PBordGamma n (1 + l)).obj (1 : ℕ))
        (gammaBase (PBordGamma n (1 + l)) (PBordGamma.empty n (1 + l) 0) (1 : ℕ))
        (zeroIndex 1)).app (op ⦋0⦌) y
      (∀ i j, (PBordGamma.intervals p i).a j (ExtSimplex.vertex 0) = if j = 0 then -2 else 1) ∧
        (∀ i j, (PBordGamma.intervals p i).b j (ExtSimplex.vertex 0) = if j = 0 then -1 else 2) ∧
        PBordGamma.total p 0 = Total.toInf '' {x : Total r (1 + l) 0 | x.1 ∈ S ∧
          (∀ i : Fin (1 + l), (i : ℕ) < l → x.2.1 i = 0) ∧
          -2 < x.2.1 (Fin.addNat 0 l) ∧ x.2.1 (Fin.addNat 0 l) < -1} := by
  subst hn
  let K : Fin (1 + l) → SimplexCategory := loopIndex l (zeroIndex 1)
  let I : ∀ i : Fin (1 + l), IntSimplex (K i).len 0 := fun i => IntSimplex.gap _ 0
  have hlast : ∀ i : Fin (1 + l), ¬ (i : ℕ) < l → i = Fin.addNat 0 l := fun i hi => by
    refine Fin.ext ?_
    have := i.isLt
    simp only [Fin.val_addNat, Fin.val_zero]
    omega
  have hlen0 : (K (Fin.addNat 0 l)).len = 0 := by
    rw [show K (Fin.addNat 0 l) = zeroIndex 1 0 from loopIndex_addNat l (zeroIndex 1) 0]
  let N : Set ((Fin r → ℝ) × (Fin (1 + l) → ℝ)) :=
    {y | y.1 ∈ S ∧ (∀ i : Fin (1 + l), (i : ℕ) < l → y.2 i = 0) ∧
      -2 < y.2 (Fin.addNat 0 l) ∧ y.2 (Fin.addNat 0 l) < -1}
  have hboxI : ∀ t : Fin (1 + l) → ℝ, (∀ i : Fin (1 + l), (i : ℕ) < l → t i = 0) →
      -2 < t (Fin.addNat 0 l) → t (Fin.addNat 0 l) < -1 →
      ∀ i, (I i).a 0 (ExtSimplex.vertex 0) < t i ∧
        t i < (I i).b (Fin.last (K i).len) (ExtSimplex.vertex 0) := by
    intro t h0 h1 h2 i
    show (if (0 : Fin ((K i).len + 1)) = 0 then (-2 : ℝ) else 1) < t i ∧
      t i < if Fin.last (K i).len = 0 then (-1 : ℝ) else 2
    rw [if_pos rfl]
    by_cases hi : (i : ℕ) < l
    · rw [h0 i hi, if_neg (fun h => by
        have := congrArg Fin.val h
        rw [Fin.val_last, len_loopIndex_of_lt l (zeroIndex 1) i hi] at this
        exact one_ne_zero this)]
      exact ⟨by norm_num, by norm_num⟩
    · rw [hlast i hi, if_pos (Fin.ext (by rw [Fin.val_last, hlen0]; rfl))]
      exact ⟨h1, h2⟩
  -- the equations: those of `S` and the first `l` heights
  let π : (Fin r → ℝ) × (Fin (1 + l) → ℝ) →L[ℝ] (Fin l → ℝ) :=
    (ContinuousLinearMap.pi fun i : Fin l =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (1 + l) => ℝ) ⟨i, by omega⟩).comp
      (ContinuousLinearMap.snd ℝ _ _)
  let W : Set ((Fin r → ℝ) × (Fin (1 + l) → ℝ)) :=
    {y | -2 < y.2 (Fin.addNat 0 l) ∧ y.2 (Fin.addNat 0 l) < -1}
  have hπc : Continuous fun y : (Fin r → ℝ) × (Fin (1 + l) → ℝ) => y.2 (Fin.addNat 0 l) :=
    (continuous_apply _).comp continuous_snd
  have hW : IsOpen W := (isOpen_lt continuous_const hπc).inter (isOpen_lt hπc continuous_const)
  have hN : ∀ y, y ∈ N ↔ y.1 ∈ S ∧ π y = 0 ∧ y ∈ W := fun y =>
    ⟨fun h => ⟨h.1, funext fun i => h.2.1 ⟨i, by omega⟩ i.isLt, h.2.2⟩,
      fun h => ⟨h.1, fun i hi => congrFun h.2.1 ⟨i, hi⟩, h.2.2⟩⟩
  have hloc : ∀ y ∈ N, ∃ (c : ℕ) (G : (Fin r → ℝ) × (Fin (1 + l) → ℝ) → Fin c → ℝ),
      c + (1 + k) = Module.finrank ℝ ((Fin r → ℝ) × (Fin (1 + l) → ℝ)) ∧
      IsLocalEquation N y G ∧
      ∀ s : ℝ, ∃ e, fderiv ℝ G y e = 0 ∧ e.2 (Fin.addNat 0 l) = s := by
    intro y hy
    obtain ⟨c, F, hcd, hF, hFs, U, hU, hyU, hSU⟩ := hS y.1 hy.1
    let A : (Fin c → ℝ) × (Fin l → ℝ) →L[ℝ] (Fin (c + l) → ℝ) :=
      ContinuousLinearMap.pi (Fin.addCases
        (fun i => (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _))
        (fun i => (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)))
    have hAl : ∀ q i, A q (Fin.castAdd l i) = q.1 i := fun q i => by simp [A]
    have hAr : ∀ q i, A q (Fin.natAdd c i) = q.2 i := fun q i => by simp [A]
    let G : (Fin r → ℝ) × (Fin (1 + l) → ℝ) → Fin (c + l) → ℝ := fun z => A (F z.1, π z)
    have hG : ContDiff ℝ ∞ G :=
      A.contDiff.comp ((hF.comp contDiff_fst).prodMk π.contDiff)
    have hd : fderiv ℝ G y = A.comp (((fderiv ℝ F y.1).comp
        (ContinuousLinearMap.fst ℝ (Fin r → ℝ) (Fin (1 + l) → ℝ))).prod π) :=
      (A.hasFDerivAt.comp y (((hF.differentiable (by simp) y.1).hasFDerivAt.comp y
        hasFDerivAt_fst).prodMk π.hasFDerivAt)).fderiv
    refine ⟨c + l, G, ?_, ⟨hG, fun w => ?_, (fun z => z.1) ⁻¹' U ∩ W,
      (hU.preimage continuous_fst).inter hW, ⟨hyU, hy.2.2⟩, ?_⟩, fun s => ?_⟩
    · rw [Module.finrank_fin_fun] at hcd
      rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]
      omega
    · obtain ⟨e, he⟩ := hFs fun i => w (Fin.castAdd l i)
      refine ⟨(e, fun j => if h : (j : ℕ) < l then w (Fin.natAdd c ⟨j, h⟩) else 0), ?_⟩
      rw [hd]
      funext q
      induction q using Fin.addCases with
      | left i => exact (hAl _ i).trans (congrFun he i)
      | right i => exact (hAr _ i).trans (dif_pos i.isLt)
    · ext z
      have hz := Set.ext_iff.mp hSU z.1
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff] at hz ⊢
      constructor
      · rintro ⟨hzN, hzU, hzW⟩
        obtain ⟨hzS, hz0, -⟩ := (hN z).1 hzN
        refine ⟨funext fun q => ?_, hzU, hzW⟩
        induction q using Fin.addCases with
        | left i => exact (hAl _ i).trans (congrFun (hz.1 ⟨hzS, hzU⟩).1 i)
        | right i => exact (hAr _ i).trans (congrFun hz0 i)
      · rintro ⟨hz0, hzU, hzW⟩
        refine ⟨(hN z).2 ⟨(hz.2 ⟨funext fun i => ?_, hzU⟩).1, funext fun i => ?_, hzW⟩, hzU, hzW⟩
        · exact (hAl _ i).symm.trans (congrFun hz0 (Fin.castAdd l i))
        · exact (hAr _ i).symm.trans (congrFun hz0 (Fin.natAdd c i))
    · refine ⟨(0, Pi.single (Fin.addNat 0 l) s), ?_, Pi.single_eq_same _ _⟩
      rw [hd]
      funext q
      induction q using Fin.addCases with
      | left i => exact (hAl _ i).trans (congrFun (fderiv ℝ F y.1).map_zero i)
      | right i =>
        refine (hAr _ i).trans (Pi.single_eq_of_ne (fun h => ?_) _)
        have := congrArg Fin.val h
        simp only [Fin.val_addNat, Fin.val_zero] at this
        omega
  obtain ⟨σ, hI, hM⟩ := PBordSimplex.exists_of_isSubmanifold (n := 1 + k) I N
    (fun y hy => hboxI y.2 hy.2.1 hy.2.2.1 hy.2.2.2)
    (hb.subset (by rintro _ ⟨y, hy, rfl⟩; exact hy.1))
    (by
      intro y hy hbox
      have hA : IsClosed {y : (Fin r → ℝ) × (Fin (1 + l) → ℝ) | y.1 ∈ S ∧ π y = 0} :=
        (hc.preimage continuous_fst).inter (isClosed_eq π.continuous continuous_const)
      have h1 := hA.closure_subset_iff.2 (fun z hz => ⟨((hN z).1 hz).1, ((hN z).1 hz).2.1⟩) hy
      refine (hN y).2 ⟨h1.1, h1.2, ?_⟩
      have h2 := hbox (Fin.addNat 0 l)
      exact ⟨h2.1, lt_of_lt_of_eq h2.2 (if_pos (Fin.ext (by rw [Fin.val_last, hlen0]; rfl)))⟩)
    (fun y hy => by
      obtain ⟨c, G, hcd, hG, -⟩ := hloc y hy
      exact ⟨c, G, hcd, hG⟩)
    (by
      intro i j y hy h1 h2
      obtain ⟨c, G, hcd, hG, hlift⟩ := hloc y hy
      have hi : i = Fin.addNat 0 l := by
        refine hlast i fun hil => ?_
        have h0 := hy.2.1 i hil
        change (if j = 0 then (-2 : ℝ) else 1) ≤ y.2 i at h1
        change y.2 i ≤ if j = 0 then (-1 : ℝ) else 2 at h2
        rw [h0] at h1 h2
        split_ifs at h1 h2 <;> linarith
      refine ⟨hy, c, G, hcd, hG, fun _ _ => trivial, fun w _ => ?_⟩
      obtain ⟨e, he, hel⟩ := hlift (w ⟨i, le_rfl⟩)
      refine ⟨e, he, funext fun q => ?_⟩
      have hq : q.1 = i := by
        refine le_antisymm ?_ q.2
        have := q.1.isLt
        have := congrArg Fin.val hi
        simp only [Fin.val_addNat, Fin.val_zero] at this
        exact Fin.le_def.2 (by omega)
      show e.2 q.1 = w q
      rw [show q = ⟨i, le_rfl⟩ from Subtype.ext hq]
      exact (congrArg e.2 hi).trans hel)
  let p : (((PBordGamma (1 + k) (1 + l)).obj (1 : ℕ)).obj (op K)) _⦋0⦌ :=
    ⟨(I, fun _ => Total.toInf '' σ.M), ⟨r, fun _ => ⟨σ, hI, rfl⟩⟩,
      fun β β' h => absurd (Subsingleton.elim (α := Fin 1) β β') h⟩
  obtain ⟨y, hy⟩ := PBordGamma.exists_toCell_eq_of_faces_eq_empty (1 + k) l (zeroIndex 1) p
    (by
      intro L φ i hi hφ
      refine Set.eq_empty_iff_forall_notMem.2 ?_
      rintro z ⟨⟨x, hx, rfl⟩, hbox⟩
      rw [hM] at hx
      have h0 : x.2.1 i = 0 := hx.2.1 i hi
      obtain ⟨h1, h2⟩ := hbox i
      have h1' : (if (φ i).toOrderHom 0 = 0 then (-2 : ℝ) else 1) < x.2.1 i := h1
      have h2' : x.2.1 i < if (φ i).toOrderHom 0 = 0 then (-1 : ℝ) else 2 :=
        lt_of_lt_of_eq h2 (by rw [hφ 0 (Fin.last _)]; rfl)
      rw [h0] at h1' h2'
      split_ifs at h1' h2' <;> linarith)
  refine ⟨y, ?_⟩
  dsimp only
  rw [hy]
  refine ⟨fun i j => rfl, fun i j => rfl, ?_⟩
  show Total.toInf '' σ.M = _
  rw [hM]
  rfl

end HigherBord
