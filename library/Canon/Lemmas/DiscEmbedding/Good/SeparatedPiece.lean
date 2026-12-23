/-
Discs meeting only themselves are added to an open set whose loops die.
-/
import Canon.Lemmas.DiscEmbedding.Grope.StoreyLoops.Discs
import Canon.Lemmas.FundamentalGroup.ThinNeighbourhood
import Canon.Lemmas.Port.Topology.FundamentalGroupFG
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Discs separated from one another beside a thin open set

Let `W` be open, `U ⊆ W` open and path connected with loops dying in `W`, and `K` compact with
`K ∩ W ⊆ U`.  Let plumbed discs have rims in `K` and interiors in `W`, meet only themselves with
double point loops dying in `W`, and be tied at their points in `K` to the rims by paths in `U`.
Then an open subset `V` of `W` whose loops die in `W` contains the discs and what `U` has near
`K`.

Each disc is a piece, so it has a thin path connected neighbourhood whose loops die in `W`.  Both
there and in `U` the classes of paths from a base point are well defined; they agree on an open
set containing the points of the discs in `K`, and away from that set the discs and `K` are apart.

## Main results

* `DiscEmbedding.LoopNullPiece.exists_isOpen_loops_null`: thin neighbourhoods of pieces.
* `DiscEmbedding.loops_null_of_classes`: open sets with agreeing classes of paths.
* `DiscEmbedding.exists_isOpen_union_loops_null`: their use for compact sets near `K`.
* `DiscEmbedding.PlumbedDiscs.exists_separated_nbhd`: the open sets.
-/

open Set Function Metric
open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace DiscEmbedding

variable {M : Type*} [TopologicalSpace M]

/-- In a set whose loops die two paths with the same ends are homotopic. -/
theorem homotopic_of_loops_null {X : Type*} [TopologicalSpace X] {V : Set X}
    (h : ∀ (x : X) (c : Path x x), (∀ t, c t ∈ V) → c.Homotopic (Path.refl x)) {x y : X}
    {p q : Path x y} (hp : ∀ t, p t ∈ V) (hq : ∀ t, q t ∈ V) : p.Homotopic q :=
  homotopic_of_trans_symm (h x _ (trans_apply_mem hp (symm_apply_mem hq)))

/-- A loop whose conjugate dies dies. -/
theorem homotopic_refl_of_conj {X : Type*} [TopologicalSpace X] {x y : X} {c : Path x x}
    {p : Path x y} (h : (p.symm.trans (c.trans p)).Homotopic (Path.refl y)) :
    c.Homotopic (Path.refl x) := by
  rw [← Path.Homotopic.Quotient.eq] at h ⊢
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.mk_refl] at h ⊢
  have h' := congrArg (fun r => ((Path.Homotopic.Quotient.mk p).trans r).trans
    (Path.Homotopic.Quotient.mk p).symm) h
  simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl] at h'
  rwa [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans] at h'

/-- **Loops die** in the union of open sets when to each point of it one class of paths from a base
point is given, and along a path in one of the sets the class changes by the path. -/
theorem loops_null_of_classes {X : Type*} [TopologicalSpace X] {κ : Type*} {P : κ → Set X}
    (hP : ∀ j, IsOpen (P j)) {a : X} (R : ∀ x : X, Path.Homotopic.Quotient a x → Prop)
    (hex : ∀ x ∈ ⋃ j, P j, ∃ q, R x q)
    (huniq : ∀ x ∈ ⋃ j, P j, ∀ q q', R x q → R x q' → q = q')
    (hcompat : ∀ j (y z : X) (p : Path y z), (∀ t, p t ∈ P j) → ∀ q, R y q →
      R z (q.trans (Path.Homotopic.Quotient.mk p)))
    {x : X} (c : Path x x) (hc : ∀ t, c t ∈ ⋃ j, P j) : c.Homotopic (Path.refl x) := by
  obtain ⟨t, ht0, htmono, ⟨n, htn⟩, htc⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun j => c ⁻¹' P j) (fun j => (hP j).preimage c.continuous)
    (fun s _ => by simpa using hc s)
  obtain ⟨q₀, hq₀⟩ := hex (c (t 0)) (hc _)
  have key : ∀ m, R (c (t m)) (q₀.trans (Path.Homotopic.Quotient.mk (c.subpath (t 0) (t m)))) := by
    intro m
    induction m with
    | zero => simpa [Path.subpath_self] using hq₀
    | succ m ih =>
      obtain ⟨j, hj⟩ := htc m
      have h := hcompat j _ _ (c.subpath (t m) (t (m + 1))) (fun s => hj (by
        rw [← uIcc_of_le (htmono (Nat.le_succ m)), ← Path.range_subpathAux]
        exact mem_range_self _)) _ ih
      rwa [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.eq.2 ⟨Path.Homotopy.subpathTransSubpath c _ _ _⟩] at h
  have h0 : c (t 0) = x := by rw [ht0, c.source]
  have h1 : c (t n) = x := by rw [htn n le_rfl, c.target]
  have hfin : ∀ (y : X) (ρ : Path (c (t 0)) y) (e : y = c (t 0)),
      R y (q₀.trans (Path.Homotopic.Quotient.mk ρ)) →
        (ρ.cast rfl e.symm).Homotopic (Path.refl _) := by
    rintro _ ρ rfl hρ
    have := congrArg (fun r => Path.Homotopic.Quotient.trans q₀.symm r)
      (huniq _ (hc _) _ _ hρ hq₀)
    simp only [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans] at this
    rw [← Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.eq] at this
    simpa using this
  have h2 := (hfin _ _ (h1.trans h0.symm) (key n)).pathCast h0.symm h0.symm
  convert h2 using 1
  · ext s
    simp [Path.subpath, ht0, htn n le_rfl]
  · ext s
    simp [h0]

variable [RegularSpace M] [LocallyPathConnectedSpace M]

/-- **A piece has a neighbourhood whose loops die**, path connected and inside a given one. -/
theorem LoopNullPiece.exists_isOpen_loops_null {W P G : Set M}
    (hsc : ∀ x ∈ W, ∃ B, IsOpen B ∧ x ∈ B ∧ B ⊆ W ∧ IsSimplyConnected B) (hPW : P ⊆ W)
    (hP : LoopNullPiece (Subtype.val ⁻¹' P : Set ↥W)) (hG : IsOpen G) (hPG : P ⊆ G) :
    ∃ V, IsOpen V ∧ IsPathConnected V ∧ P ⊆ V ∧ V ⊆ G ∧ V ⊆ W ∧
      ∀ (x : ↥W) (c : Path x x), (∀ t, (c t : M) ∈ V) → c.Homotopic (Path.refl x) := by
  have himg : Subtype.val '' (Subtype.val ⁻¹' P : Set ↥W) = P := by
    rw [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.2 hPW]
  have hPc : IsCompact P := himg ▸ hP.isCompact.image continuous_subtype_val
  have hPp : IsPathConnected P := himg ▸ hP.isPathConnected.image continuous_subtype_val
  have := hP.locallyPathConnected
  let e : (Subtype.val ⁻¹' P : Set ↥W) ≃ₜ P :=
    { toFun := fun z => ⟨z.1.1, z.2⟩
      invFun := fun z => ⟨⟨z.1, hPW z.2⟩, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have : LocallyPathConnectedSpace P := e.isQuotientMap.locallyPathConnectedSpace
  obtain ⟨U, hU, hPU, hUW, -, hinto⟩ := FundamentalGroup.exists_isOpen_forall_homotopic_into
    hPc hPW fun x hx => hsc x (hPW hx)
  obtain ⟨x₀, hx₀⟩ := hPp.nonempty
  have hx₀' : x₀ ∈ U ∩ G := ⟨hPU hx₀, hPG hx₀⟩
  have hsub : pathComponentIn (U ∩ G) x₀ ⊆ U ∩ G := pathComponentIn_subset
  have hV : IsPathConnected (pathComponentIn (U ∩ G) x₀) := isPathConnected_pathComponentIn hx₀'
  refine ⟨_, (hU.inter hG).pathComponentIn x₀, hV, fun y hy =>
    (hPp.joinedIn x₀ hx₀ y hy).mono fun z hz => ⟨hPU hz, hPG hz⟩,
    hsub.trans inter_subset_right, (hsub.trans inter_subset_left).trans hUW, fun x c hc => ?_⟩
  have hxV : (x : M) ∈ pathComponentIn (U ∩ G) x₀ := by simpa using hc 0
  have hj := hV.joinedIn _ hxV x₀ (mem_pathComponentIn_self hx₀')
  let p : Path x (⟨x₀, hPW hx₀⟩ : ↥W) :=
    { toFun := fun t => ⟨hj.somePath t, hUW (hsub (hj.somePath_mem t)).1⟩
      continuous_toFun := hj.somePath.continuous.subtype_mk _
      source' := Subtype.ext hj.somePath.source
      target' := Subtype.ext hj.somePath.target }
  have hp : ∀ t, (p t : M) ∈ U := fun t => (hsub (hj.somePath_mem t)).1
  refine homotopic_refl_of_conj (p := p) ?_
  obtain ⟨δ, hδ, hhom⟩ := hinto (a := ⟨x₀, hPW hx₀⟩) (b := ⟨x₀, hPW hx₀⟩) hx₀ hx₀
    (p.symm.trans (c.trans p)) fun t => trans_apply_mem (S := Subtype.val ⁻¹' U)
      (symm_apply_mem hp) (fun s => trans_apply_mem (S := Subtype.val ⁻¹' U)
        (fun r => (hsub (hc r)).1) hp s) t
  exact hhom.trans (hP.homotopic hδ fun _ => hx₀)

omit [RegularSpace M] in
/-- **Open sets with null loops joined along compact sets.**  `U` and disjoint thin sets `O i`
with compact sets `Q i`, all with loops dying in `W`, give an open set containing what `U` has
near the compact `K` and what each `O i` has near the `Q i` whose loops die, if each point of `Q i`
in `K` is joined in `U ∩ O i` to the base point `b i`. -/
theorem exists_isOpen_union_loops_null [T2Space M] {ι : Type*} [Finite ι] {W U K : Set M}
    {Q O : ι → Set M} {b : ι → M} (hU : IsOpen U) (hUc : IsPathConnected U)
    (hUW : U ⊆ W)
    (hUn : ∀ (x : ↥W) (c : Path x x), (∀ t, (c t : M) ∈ U) → c.Homotopic (Path.refl x))
    (hK : IsCompact K) (hQ : ∀ i, IsCompact (Q i)) (hO : ∀ i, IsOpen (O i))
    (hOc : ∀ i, IsPathConnected (O i)) (hOW : ∀ i, O i ⊆ W)
    (hOn : ∀ i (x : ↥W) (c : Path x x), (∀ t, (c t : M) ∈ O i) → c.Homotopic (Path.refl x))
    (hOd : Pairwise (Disjoint on O)) (hb : ∀ i, b i ∈ U ∩ O i)
    (hQK : ∀ i, Q i ∩ K ⊆ pathComponentIn (U ∩ O i) (b i)) :
    ∃ (N N' V : Set M) (hVW : V ⊆ W), IsOpen N ∧ IsOpen N' ∧ IsOpen V ∧ K ⊆ N ∧ N ∩ U ⊆ V ∧
      ⋃ i, Q i ⊆ N' ∧ (∀ i, N' ∩ O i ⊆ V) ∧
      ∀ (p : ↥V) (c : Path p p),
        (c.map (continuous_inclusion hVW)).Homotopic (Path.refl _) := by
  set E := ⋃ i, pathComponentIn (U ∩ O i) (b i)
  have hE : IsOpen E := isOpen_iUnion fun i => (hU.inter (hO i)).pathComponentIn _
  -- away from `E` the compact sets are apart
  obtain ⟨A, B, hA, hB, hKA, hQB, hAB⟩ := SeparatedNhds.of_isCompact_isCompact
    (hK.diff hE) ((isCompact_iUnion hQ).diff hE) (disjoint_left.2 fun y hy hy' => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hy'.1
      exact hy.2 (mem_iUnion.2 ⟨i, hQK i ⟨hi, hy.1⟩⟩))
  set N := A ∪ E
  set V₂ := (⋃ i, O i) ∩ (B ∪ E)
  have hVW : U ∩ N ∪ V₂ ⊆ W := union_subset (inter_subset_left.trans hUW)
    (inter_subset_left.trans (iUnion_subset hOW))
  refine ⟨N, B ∪ E, U ∩ N ∪ V₂, hVW, hA.union hE, hB.union hE,
    (hU.inter (hA.union hE)).union ((isOpen_iUnion hO).inter (hB.union hE)),
    fun y hy => or_iff_not_imp_right.2 fun h => hKA ⟨hy, h⟩, fun y hy => Or.inl ⟨hy.2, hy.1⟩,
    fun y hy => or_iff_not_imp_right.2 fun h => hQB ⟨hy, h⟩,
    fun i y hy => Or.inr ⟨mem_iUnion.2 ⟨i, hy.2⟩, hy.1⟩, fun p c => ?_⟩
  -- the classes
  obtain ⟨p₀, hp₀⟩ := hUc.nonempty
  have hUp : IsPathConnected (Subtype.val ⁻¹' U : Set ↥W) := hUc.preimage_coe hUW
  have hOp : ∀ i, IsPathConnected (Subtype.val ⁻¹' O i : Set ↥W) := fun i =>
    (hOc i).preimage_coe (hOW i)
  let a : ↥W := ⟨p₀, hUW hp₀⟩
  let b' : ι → ↥W := fun i => ⟨b i, hUW (hb i).1⟩
  choose P hP using fun i => hUp.joinedIn a hp₀ (b' i) (hb i).1
  let R : ∀ y : ↥W, Path.Homotopic.Quotient a y → Prop := fun y q =>
    ((y : M) ∈ U ∩ N ∧ ∃ p : Path a y, (∀ t, (p t : M) ∈ U) ∧
      q = Path.Homotopic.Quotient.mk p) ∨
    ((y : M) ∈ V₂ ∧ ∃ i, ∃ r : Path (b' i) y, (∀ t, (r t : M) ∈ O i) ∧
      q = Path.Homotopic.Quotient.mk ((P i).trans r))
  have hUU : ∀ {y : ↥W} (q q' : Path a y), (∀ t, (q t : M) ∈ U) → (∀ t, (q' t : M) ∈ U) →
      q.Homotopic q' := fun q q' hq hq' =>
    homotopic_of_loops_null (V := Subtype.val ⁻¹' U) hUn hq hq'
  have hOO : ∀ {i j : ι} {y : ↥W} (r : Path (b' i) y) (r' : Path (b' j) y),
      (∀ t, (r t : M) ∈ O i) → (∀ t, (r' t : M) ∈ O j) →
        ((P i).trans r).Homotopic ((P j).trans r') := fun {i j y} r r' hr hr' => by
    obtain rfl : i = j := hOd.eq (not_disjoint_iff.2 ⟨y, by simpa using hr 1, by simpa using hr' 1⟩)
    exact (Path.Homotopic.refl _).hcomp
      (homotopic_of_loops_null (V := Subtype.val ⁻¹' O i) (hOn i) hr hr')
  have hUO : ∀ {i : ι} {y : ↥W} (q : Path a y) (r : Path (b' i) y), (y : M) ∈ N →
      (y : M) ∈ V₂ → (∀ t, (q t : M) ∈ U) → (∀ t, (r t : M) ∈ O i) →
        q.Homotopic ((P i).trans r) := by
    intro i y q r hN hV hq hr
    have hyE : (y : M) ∈ E := hN.elim
      (fun h => hV.2.elim (fun h' => absurd h' (disjoint_left.1 hAB h)) id) id
    obtain ⟨j, hj⟩ := mem_iUnion.1 hyE
    obtain ⟨ρ, hρ⟩ := (show JoinedIn (U ∩ O j) (b j) (y : M) from hj)
    let ρ' : Path (b' j) y :=
      { toFun := fun t => ⟨ρ t, hUW (hρ t).1⟩
        continuous_toFun := ρ.continuous.subtype_mk _
        source' := Subtype.ext ρ.source
        target' := Subtype.ext ρ.target }
    exact (hUU q ((P j).trans ρ') hq fun t => trans_apply_mem (S := Subtype.val ⁻¹' U) (hP j)
      (fun t => (hρ t).1) t).trans (hOO ρ' r (fun t => (hρ t).2) hr)
  let S : Bool → Set ↥W := fun s => Subtype.val ⁻¹' cond s (U ∩ N) V₂
  have hS : ∀ y : ↥W, y ∈ ⋃ s, S s ↔ (y : M) ∈ U ∩ N ∪ V₂ := fun y => by
    rw [mem_iUnion, Bool.exists_bool]
    exact or_comm
  refine loops_null_of_classes (P := S) (fun s => ?_) R (fun y hy => ?_)
    (fun y _ q q' hq hq' => ?_) (fun s y z w hw q hq => ?_) (c.map (continuous_inclusion hVW))
    fun t => (hS _).2 (c t).2
  · cases s
    exacts [((isOpen_iUnion hO).inter (hB.union hE)).preimage continuous_subtype_val,
      (hU.inter (hA.union hE)).preimage continuous_subtype_val]
  · rcases (hS y).1 hy with h | h
    · exact ⟨_, Or.inl ⟨h, _, (hUp.joinedIn a hp₀ y h.1).somePath_mem, rfl⟩⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h.1
      exact ⟨_, Or.inr ⟨h, i, _, ((hOp i).joinedIn (b' i) (hb i).2 y hi).somePath_mem, rfl⟩⟩
  · rcases hq with ⟨h, q, hq, rfl⟩ | ⟨h, i, r, hr, rfl⟩ <;>
      rcases hq' with ⟨h', q', hq', rfl⟩ | ⟨h', j, r', hr', rfl⟩ <;>
      rw [Path.Homotopic.Quotient.eq]
    exacts [hUU q q' hq hq', hUO q r' h.2 h' hq hr', (hUO q' r h'.2 h hq' hr).symm,
      hOO r r' hr hr']
  · have hwy : (y : M) ∈ cond s (U ∩ N) V₂ := by simpa [S] using hw 0
    have hwz : (z : M) ∈ cond s (U ∩ N) V₂ := by simpa [S] using hw 1
    cases s with
    | true =>
      obtain ⟨p, hp, rfl⟩ : ∃ p : Path a y, (∀ t, (p t : M) ∈ U) ∧
          q = Path.Homotopic.Quotient.mk p := by
        rcases hq with ⟨-, p, hp, rfl⟩ | ⟨h, i, r, hr, rfl⟩
        · exact ⟨p, hp, rfl⟩
        · have hj := hUp.joinedIn a hp₀ y hwy.1
          exact ⟨_, hj.somePath_mem, Path.Homotopic.Quotient.eq.2
            (hUO _ r hwy.2 h hj.somePath_mem hr).symm⟩
      exact Or.inl ⟨hwz, p.trans w,
        fun t => trans_apply_mem (S := Subtype.val ⁻¹' U) hp (fun s => (hw s).1) t,
        (Path.Homotopic.Quotient.mk_trans _ _).symm⟩
    | false =>
      obtain ⟨i, hi⟩ := mem_iUnion.1 hwy.1
      have hwO : ∀ t, (w t : M) ∈ O i := fun t => by
        have hpre : IsPreconnected (range fun t => (w t : M)) :=
          isPreconnected_range (continuous_subtype_val.comp w.continuous)
        refine IsPreconnected.subset_left_of_subset_union (s := range fun t => (w t : M)) (hO i)
          (isOpen_biUnion fun j _ => hO j)
          (disjoint_iUnion₂_right.2 fun j (hj : j ≠ i) => hOd hj.symm) ?_
          ⟨(y : M), mem_range.2 ⟨0, congrArg Subtype.val w.source⟩, hi⟩
          hpre (mem_range_self t)
        rintro _ ⟨s, rfl⟩
        obtain ⟨j, hj⟩ := mem_iUnion.1 (hw s).1
        rcases eq_or_ne j i with rfl | hne
        · exact Or.inl hj
        · exact Or.inr (mem_iUnion₂.2 ⟨j, hne, hj⟩)
      obtain ⟨r, hr, rfl⟩ : ∃ r : Path (b' i) y, (∀ t, (r t : M) ∈ O i) ∧
          q = Path.Homotopic.Quotient.mk ((P i).trans r) := by
        have hj := (hOp i).joinedIn (b' i) (hb i).2 y hi
        refine ⟨_, hj.somePath_mem, ?_⟩
        rcases hq with ⟨h, p, hp, rfl⟩ | ⟨-, j, r, hr, rfl⟩
        · exact Path.Homotopic.Quotient.eq.2 (hUO p _ h.2 hwy hp hj.somePath_mem)
        · exact Path.Homotopic.Quotient.eq.2 (hOO r _ hr hj.somePath_mem)
      refine Or.inr ⟨hwz, i, r.trans w,
        fun t => trans_apply_mem (S := Subtype.val ⁻¹' O i) hr hwO t, ?_⟩
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]

end DiscEmbedding

namespace DiscEmbedding.PlumbedDiscs

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [T2Space M] {ι : Type*} [Finite ι]

/-- **Discs meeting only themselves are added to the open set near `K`.** -/
theorem exists_separated_nbhd (D : PlumbedDiscs J M ι) {W U K : Set M} (hW : IsOpen W)
    (hU : IsOpen U) (hUc : IsPathConnected U) (hUW : U ⊆ W)
    (hnull : ∀ (p : ↥U) (c : Path p p),
      (c.map (continuous_inclusion hUW)).Homotopic (Path.refl _))
    (hK : IsCompact K) (hKU : K ∩ W ⊆ U) (hrim : ∀ i, D.rim i ⊆ K ∩ W)
    (hball : ∀ i, ∀ x ∈ ball (0 : ℂ) 1, D.toFun i (x, 0) ∈ W)
    (hself : ∀ z ∈ D.pairs, z.1.1 = z.2.1 ∧ ∃ l : Path z.1.2 z.2.2, (∀ t, ‖l t‖ ≤ 1) ∧
      ∀ (x : ↥W) (c : Path x x), (∀ t, (c t : M) = D.toFun z.1.1 (l t, 0)) →
        c.Homotopic (Path.refl x))
    (htie : ∀ i x, ‖x‖ ≤ 1 → D.toFun i (x, 0) ∈ K → ∃ a, ‖a‖ = 1 ∧ ∃ l : Path a x,
      ∀ t, ‖l t‖ ≤ 1 ∧ D.toFun i (l t, 0) ∈ U) :
    ∃ (N V : Set M) (hVW : V ⊆ W), IsOpen N ∧ IsOpen V ∧ K ⊆ N ∧ N ∩ U ⊆ V ∧ D.support ⊆ V ∧
      ∀ (p : ↥V) (c : Path p p), (c.map (continuous_inclusion hVW)).Homotopic (Path.refl _) := by
  classical
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional J
  have : LocallyPathConnectedSpace M :=
    ⟨fun x => (Filter.hasBasis_self).2 fun O hO => by
      obtain ⟨B, hBO, hB, hxB, hBs⟩ := Port.exists_isOpen_isSimplyConnected_subset J x O hO
      exact ⟨B, hB.mem_nhds hxB, hBs.isPathConnected, hBO⟩⟩
  have hsc : ∀ x ∈ W, ∃ B, IsOpen B ∧ x ∈ B ∧ B ⊆ W ∧ IsSimplyConnected B := fun x hx => by
    obtain ⟨B, hBW, hB, hxB, hBs⟩ :=
      Port.exists_isOpen_isSimplyConnected_subset J x W (hW.mem_nhds hx)
    exact ⟨B, hB, hxB, hBW, hBs⟩
  have hX : ∀ x : ↥W, ∃ V ∈ 𝓝 x, ∀ (a : ↥W) (l : Path a a), (∀ t, l t ∈ V) →
      l.Homotopic (Path.refl a) := fun x => by
    obtain ⟨B, hB, hxB, hBW, hBs⟩ := hsc x x.2
    exact ⟨Subtype.val ⁻¹' B, (hB.preimage continuous_subtype_val).mem_nhds hxB, fun a l hl =>
      FundamentalGroup.homotopic_of_subset_isSimplyConnected hBs hBW l _ hl
        fun _ => by simpa using hl 0⟩
  -- the loops of `U`
  have hUn : ∀ (x : ↥W) (c : Path x x), (∀ t, c t ∈ (Subtype.val ⁻¹' U : Set ↥W)) →
      c.Homotopic (Path.refl x) := fun x c hc => by
    let c' : Path (⟨x, by simpa using hc 0⟩ : ↥U) ⟨x, by simpa using hc 0⟩ :=
      { toFun := fun t => ⟨c t, hc t⟩
        continuous_toFun := by fun_prop
        source' := Subtype.ext (by simp)
        target' := Subtype.ext (by simp) }
    exact hnull _ c'
  -- the discs
  have := isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : ℂ) 1)
  have := (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  have : SimplyConnectedSpace (closedBall (0 : ℂ) 1) := inferInstance
  have hdisc : ∀ i, ∀ x ∈ closedBall (0 : ℂ) 1, D.toFun i (x, 0) ∈ W := fun i x hx => by
    rcases (mem_closedBall_zero_iff.1 hx).lt_or_eq with h | h
    · exact hball i x (mem_ball_zero_iff.2 h)
    · exact (hrim i ⟨x, mem_sphere_zero_iff_norm.2 h, rfl⟩).2
  have hDW : ∀ i, D.disc i ⊆ W := fun i => by
    rintro _ ⟨x, hx, rfl⟩
    exact hdisc i x hx
  have hDc : ∀ i, IsCompact (D.disc i) := fun i =>
    (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
    (((D.contMDiffOn i).continuousOn).comp (by fun_prop) fun x hx =>
      ⟨closedBall_subset_ball one_lt_two hx, by simpa using D.radius_pos⟩)
  have h0 : ‖(0 : ℂ)‖ < D.radius := by simpa using D.radius_pos
  let φ : ∀ i, C(closedBall (0 : ℂ) 1, ↥W) := fun i =>
    ⟨fun x => ⟨D.toFun i (x, 0), hdisc i x x.2⟩,
      ((D.contMDiffOn i).continuousOn.comp_continuous (by fun_prop) fun x =>
        ⟨closedBall_subset_ball one_lt_two x.2, by simpa using D.radius_pos⟩).subtype_mk _⟩
  have hφ : ∀ i, range (φ i) = Subtype.val ⁻¹' D.disc i := fun i => Set.ext fun y => ⟨by
      rintro ⟨x, rfl⟩
      exact ⟨x, x.2, rfl⟩, by
      rintro ⟨x, hx, hxy⟩
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
  have hpiece : ∀ i, LoopNullPiece (Subtype.val ⁻¹' D.disc i : Set ↥W) := fun i => by
    rw [← hφ i]
    refine LoopNullPiece.range hX (φ i) (fun u l => ?_) fun u v h => ?_
    · convert (SimplyConnectedSpace.paths_homotopic l (Path.refl u)).map (φ i) using 1
      ext t
      rfl
    · obtain ⟨-, huv, -⟩ | ⟨pq, hpq, ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩⟩ :=
        PlumbedDiscs.eq_cases u.2 v.2 h0 h0 (congrArg Subtype.val h)
      · obtain rfl := Subtype.ext huv
        refine ⟨Path.refl u, ?_⟩
        convert Path.Homotopic.refl _ using 1
        ext t
        rfl
      all_goals
        obtain ⟨-, l, hl, hloop⟩ := hself pq hpq
        simp only [sheetFlip_zero, add_zero] at h3 h4
      · let l' : Path u v :=
          { toFun := fun t => ⟨l t, mem_closedBall_zero_iff.2 (hl t)⟩
            continuous_toFun := l.continuous.subtype_mk _
            source' := Subtype.ext (by simp [h3])
            target' := Subtype.ext (by simp [h4]) }
        exact ⟨l', hloop _ _ fun t => by simp [φ, l', h1]⟩
      · let l' : Path v u :=
          { toFun := fun t => ⟨l t, mem_closedBall_zero_iff.2 (hl t)⟩
            continuous_toFun := l.continuous.subtype_mk _
            source' := Subtype.ext (by simp [h3])
            target' := Subtype.ext (by simp [h4]) }
        have hn := hloop _ ((l'.map (φ i).continuous).cast rfl h.symm)
          fun t => by simp [φ, l', h2]
        refine ⟨l'.symm, ?_⟩
        have h' := hn.symm₂.pathCast h h
        convert h' using 1 <;> ext t <;> first | rfl | simp [h]
  have hdd : ∀ i j, i ≠ j → Disjoint (D.disc i) (D.disc j) := fun i j hij =>
    disjoint_left.2 fun y => by
      rintro ⟨x, hx, rfl⟩ ⟨x', hx', he⟩
      obtain ⟨rfl, -, -⟩ | ⟨pq, hpq, ⟨h1, h2, -, -⟩ | ⟨h1, h2, -, -⟩⟩ :=
        PlumbedDiscs.eq_cases hx hx' h0 h0 (he.symm : D.toFun i (x, 0) = D.toFun j (x', 0))
      · exact hij rfl
      · exact hij (h1.symm.trans ((hself pq hpq).1.trans h2))
      · exact hij (h1.symm.trans ((hself pq hpq).1.symm.trans h2))
  -- disjoint thin neighbourhoods of the discs
  have hsep : ∀ i j, ∃ A B : Set M, IsOpen A ∧ IsOpen B ∧ D.disc i ⊆ A ∧ D.disc j ⊆ B ∧
      (i ≠ j → Disjoint A B) := fun i j => by
    by_cases hij : i = j
    · exact ⟨univ, univ, isOpen_univ, isOpen_univ, subset_univ _, subset_univ _,
        fun h => (h hij).elim⟩
    · obtain ⟨A, B, hA, hB, hiA, hjB, hAB⟩ :=
        SeparatedNhds.of_isCompact_isCompact (hDc i) (hDc j) (hdd i j hij)
      exact ⟨A, B, hA, hB, hiA, hjB, fun _ => hAB⟩
  choose A B hA hB hiA hjB hAB using hsep
  have hthin : ∀ i, ∃ O, IsOpen O ∧ IsPathConnected O ∧ D.disc i ⊆ O ∧
      O ⊆ (⋂ j, A i j ∩ B j i) ∧ O ⊆ W ∧
        ∀ (x : ↥W) (c : Path x x), (∀ t, (c t : M) ∈ O) → c.Homotopic (Path.refl x) := fun i =>
    (hpiece i).exists_isOpen_loops_null hsc (hDW i)
      (isOpen_iInter_of_finite fun j => (hA i j).inter (hB j i))
      (subset_iInter fun j => subset_inter (hiA i j) (hjB j i))
  choose O hO hOc hDO hOG hOW hOn using hthin
  suffices h : ∀ i, D.disc i ∩ K ⊆ pathComponentIn (U ∩ O i) (D.toFun i (1, 0)) by
    obtain ⟨N, N', V, hVW, hNo, -, hVo, hKN, hNU, hQN, hN'V, hn⟩ :=
      exists_isOpen_union_loops_null (Q := D.disc) (O := O)
      (b := fun i => D.toFun i (1, 0)) hU hUc hUW hUn hK hDc hO hOc hOW hOn
      (fun i j hij => (hAB i j hij).mono (fun y hy => (mem_iInter.1 (hOG i hy) j).1)
        fun y hy => (mem_iInter.1 (hOG j hy) i).2)
      (fun i => ⟨hKU (hrim i ⟨1, by simp, rfl⟩), hDO i ⟨1, by simp, rfl⟩⟩) h
    exact ⟨N, V, hVW, hNo, hVo, hKN, hNU, iUnion_subset fun i y hy =>
      hN'V i ⟨hQN (mem_iUnion.2 ⟨i, hy⟩), hDO i hy⟩, hn⟩
  intro i
  rintro _ ⟨⟨x, hx, rfl⟩, hxK⟩
  obtain ⟨a₁, ha₁, l, hl⟩ := htie i x (mem_closedBall_zero_iff.1 hx) hxK
  have hjc : JoinedIn (sphere (0 : ℂ) 1) 1 a₁ :=
    (isPathConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 zero_le_one)
      |>.joinedIn _ (by simp) _ (mem_sphere_zero_iff_norm.2 ha₁)
  have hcon : ContinuousOn (fun x => D.toFun i (x, 0)) (closedBall (0 : ℂ) 1) :=
    (D.contMDiffOn i).continuousOn.comp (by fun_prop) fun x hx =>
      ⟨closedBall_subset_ball one_lt_two hx, by simpa using D.radius_pos⟩
  have h1 : JoinedIn (U ∩ O i) (D.toFun i (1, 0)) (D.toFun i (a₁, 0)) :=
    (hjc.map_continuousOn (hcon.mono sphere_subset_closedBall)).mono (by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨hKU (hrim i ⟨y, hy, rfl⟩), hDO i ⟨y, sphere_subset_closedBall hy, rfl⟩⟩)
  have hj2 : JoinedIn {y | ‖y‖ ≤ 1 ∧ D.toFun i (y, 0) ∈ U} a₁ x := ⟨l, hl⟩
  exact h1.trans ((hj2.map_continuousOn (hcon.mono fun y hy =>
    mem_closedBall_zero_iff.2 hy.1)).mono (by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨hy.2, hDO i ⟨y, mem_closedBall_zero_iff.2 hy.1, rfl⟩⟩))

end DiscEmbedding.PlumbedDiscs

end
