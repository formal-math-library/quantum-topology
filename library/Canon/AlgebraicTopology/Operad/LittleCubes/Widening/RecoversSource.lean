import Canon.AlgebraicTopology.Operad.LittleCubes.Sanity

universe u
open Function Operad
namespace LittleCubesSanity

/-- Comparison with Lurie's `tEₖ`: under Lurie's hypotheses (an integer `k ≥ 0`, the finite set
`S = {1, …, j}`), `(littleCubes n).ops j`, `n = k`, is Lurie's space `Rect(□ᵏ × S, □ᵏ)` of
rectilinear embeddings, `□ᵏ = (−1, 1)ᵏ`, with its topology as a subspace of `(ℝ²ᵏ)ˢ` (a
rectilinear map is read as its tuple of coefficients; the statement is about the tuples). The
source's clause that `Rect(□ᵏ × S, □ᵏ)` is open in `(ℝ²ᵏ)ˢ` is not stated here: as we formalise it, by
coefficients, it fails in Lean for `k ≥ 1`, `j ≥ 1` (`littleCubes_rect_range_not_isOpen`). The
renormalisation `t ↦ 2t − 1` of `(0, 1)` onto `(−1, 1)` sends the cube `(loᵣ, hiᵣ)` to the map
`x ↦ aᵣ x + bᵣ`, `aᵣ = hiᵣ − loᵣ`, `bᵣ = hiᵣ + loᵣ − 1` (the source's formula for a rectilinear
map of one cube, with its `aᵢ > 0`). The map `c ↦ (aᵣ, bᵣ)ᵣ`
into `(ℝᵏ × ℝᵏ)ʲ` is a topological embedding, and its range is exactly the coefficients with
every `aᵣ,ᵢ > 0` whose maps send `□ᵏ` into `□ᵏ` and together form an open embedding of
`□ᵏ × S`. The open embedding is taken into `ℝᵏ`; with the clause before it, that is an open
embedding into the open set `□ᵏ` (`□ᵏ` is open in `ℝᵏ`), matching the source's definition of a
rectilinear embedding. No hypothesis beyond Lurie's is assumed.
See more: Lurie, Higher Algebra, Definition 5.1.0.1, pdf p. 758.
Catalogue: ht-con-little-n-cubes-operad. -/
theorem littleCubes_isEmbedding_rect (n j : ℕ) :
    Topology.IsEmbedding (fun c : (littleCubes n).ops j ↦ fun r ↦
      ((c.1 r).hi - (c.1 r).lo, (c.1 r).hi + (c.1 r).lo - 1)) ∧
    Set.range (fun c : (littleCubes n).ops j ↦ fun r ↦
      ((c.1 r).hi - (c.1 r).lo, (c.1 r).hi + (c.1 r).lo - 1)) =
      {p : Fin j → (Fin n → ℝ) × (Fin n → ℝ) |
        (∀ r i, 0 < (p r).1 i) ∧
        (∀ r, Set.MapsTo (fun x i ↦ (p r).1 i * x i + (p r).2 i)
          (Set.univ.pi fun _ ↦ Set.Ioo (-1) 1) (Set.univ.pi fun _ ↦ Set.Ioo (-1) 1)) ∧
        Topology.IsOpenEmbedding
          (fun q : Fin j × (Set.univ.pi fun _ : Fin n ↦ Set.Ioo (-1 : ℝ) 1) ↦
            fun i ↦ (p q.1).1 i * (q.2 : Fin n → ℝ) i + (p q.1).2 i)} := by
  have hbox : IsOpen (Set.univ.pi fun _ : Fin n ↦ Set.Ioo (-1 : ℝ) 1) :=
    isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have bounds : ∀ a b : ℝ, 0 < a →
      (∀ t ∈ Set.Ioo (-1 : ℝ) 1, a * t + b ∈ Set.Ioo (-1 : ℝ) 1) →
      -1 ≤ b - a ∧ b + a ≤ 1 := by
    intro a b ha h
    constructor
    · by_contra hlt
      rw [not_le] at hlt
      have ht : -1 < (-1 - b) / a := by rw [lt_div_iff₀ ha]; linarith
      have hm1 : -1 < min ((-1 - b) / a) 0 := lt_min ht (by norm_num)
      have hm2 : min ((-1 - b) / a) 0 ≤ (-1 - b) / a := min_le_left _ _
      have hm3 : min ((-1 - b) / a) 0 ≤ 0 := min_le_right _ _
      have hx := (h ((-1 + min ((-1 - b) / a) 0) / 2) ⟨by linarith, by linarith⟩).1
      have hle : a * ((-1 + min ((-1 - b) / a) 0) / 2) ≤ a * ((-1 - b) / a) :=
        mul_le_mul_of_nonneg_left (by linarith) ha.le
      have hc : a * ((-1 - b) / a) = -1 - b := by field_simp
      linarith
    · by_contra hlt
      rw [not_le] at hlt
      have ht : (1 - b) / a < 1 := by rw [div_lt_iff₀ ha]; linarith
      have hm1 : max ((1 - b) / a) 0 < 1 := max_lt ht (by norm_num)
      have hm2 : (1 - b) / a ≤ max ((1 - b) / a) 0 := le_max_left _ _
      have hm3 : 0 ≤ max ((1 - b) / a) 0 := le_max_right _ _
      have hx := (h ((1 + max ((1 - b) / a) 0) / 2) ⟨by linarith, by linarith⟩).2
      have hle : a * ((1 - b) / a) ≤ a * ((1 + max ((1 - b) / a) 0) / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) ha.le
      have hc : a * ((1 - b) / a) = 1 - b := by field_simp
      linarith
  refine ⟨?_, ?_⟩
  · have hg : Topology.IsInducing (fun c : (littleCubes n).ops j ↦ fun r ↦
        ((c.1 r).lo, (c.1 r).hi)) :=
      (Topology.IsInducing.piMap fun _ ↦ Topology.IsInducing.induced
        (fun c : LittleCube n ↦ (c.lo, c.hi))).comp Topology.IsInducing.subtypeVal
    have hginj : Injective (fun c : (littleCubes n).ops j ↦ fun r ↦
        ((c.1 r).lo, (c.1 r).hi)) := fun c d h ↦ Subtype.ext (funext fun r ↦
      LittleCube.ext (congrArg Prod.fst (congrFun h r)) (congrArg Prod.snd (congrFun h r)))
    have hφ : Continuous (fun q : Fin j → (Fin n → ℝ) × (Fin n → ℝ) ↦ fun r ↦
        ((q r).2 - (q r).1, (q r).2 + (q r).1 - 1)) := by fun_prop
    have hψ : Continuous (fun p : Fin j → (Fin n → ℝ) × (Fin n → ℝ) ↦ fun r ↦
        (fun i ↦ ((p r).2 i + 1 - (p r).1 i) / 2, fun i ↦ ((p r).1 i + (p r).2 i + 1) / 2)) := by
      fun_prop
    have hcomp : (fun p : Fin j → (Fin n → ℝ) × (Fin n → ℝ) ↦ fun r ↦
        (fun i ↦ ((p r).2 i + 1 - (p r).1 i) / 2, fun i ↦ ((p r).1 i + (p r).2 i + 1) / 2)) ∘
        (fun c : (littleCubes n).ops j ↦ fun r ↦
          ((c.1 r).hi - (c.1 r).lo, (c.1 r).hi + (c.1 r).lo - 1)) =
        fun c : (littleCubes n).ops j ↦ fun r ↦ ((c.1 r).lo, (c.1 r).hi) := by
      funext c r
      refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
        simp only [comp_apply, Pi.sub_apply, Pi.add_apply, Pi.one_apply] <;> ring
    refine ⟨Topology.IsInducing.of_comp (hφ.comp hg.continuous) hψ (hcomp ▸ hg), ?_⟩
    exact Injective.of_comp (f := fun p : Fin j → (Fin n → ℝ) × (Fin n → ℝ) ↦ fun r ↦
        (fun i ↦ ((p r).2 i + 1 - (p r).1 i) / 2, fun i ↦ ((p r).1 i + (p r).2 i + 1) / 2))
      (hcomp ▸ hginj)
  · ext p
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨c, rfl⟩
      have ha : ∀ r i, 0 < (c.1 r).hi i - (c.1 r).lo i := fun r i ↦
        sub_pos.2 ((c.1 r).lo_lt_hi i)
      have hkey : ∀ r (x : Fin n → ℝ), x ∈ Set.univ.pi (fun _ : Fin n ↦ Set.Ioo (-1 : ℝ) 1) →
          ∀ i, 2 * (c.1 r).lo i - 1 <
              ((c.1 r).hi i - (c.1 r).lo i) * x i + ((c.1 r).hi i + (c.1 r).lo i - 1) ∧
            ((c.1 r).hi i - (c.1 r).lo i) * x i + ((c.1 r).hi i + (c.1 r).lo i - 1) <
              2 * (c.1 r).hi i - 1 := by
        intro r x hx i
        obtain ⟨h1, h2⟩ := Set.mem_univ_pi.1 hx i
        constructor <;>
          nlinarith [mul_lt_mul_of_pos_left h1 (ha r i), mul_lt_mul_of_pos_left h2 (ha r i)]
      refine ⟨ha, fun r x hx ↦ Set.mem_univ_pi.2 fun i ↦ ?_, ?_⟩
      · obtain ⟨h1, h2⟩ := hkey r x hx i
        have := (c.1 r).zero_le_lo i
        have := (c.1 r).hi_le_one i
        constructor <;> simp only [Pi.sub_apply, Pi.add_apply, Pi.one_apply] <;> linarith
      · refine .of_continuous_injective_isOpenMap ?_ ?_ ?_
        · refine continuous_pi fun i ↦ ?_
          have h1 : Continuous fun q : Fin j × (Set.univ.pi fun _ : Fin n ↦ Set.Ioo (-1 : ℝ) 1) ↦
              (c.1 q.1).hi i - (c.1 q.1).lo i :=
            (continuous_of_discreteTopology (f := fun r ↦ (c.1 r).hi i - (c.1 r).lo i)).comp
              continuous_fst
          have h2 : Continuous fun q : Fin j × (Set.univ.pi fun _ : Fin n ↦ Set.Ioo (-1 : ℝ) 1) ↦
              (c.1 q.1).hi i + (c.1 q.1).lo i - 1 :=
            (continuous_of_discreteTopology (f := fun r ↦ (c.1 r).hi i + (c.1 r).lo i - 1)).comp
              continuous_fst
          have h3 : Continuous fun q : Fin j × (Set.univ.pi fun _ : Fin n ↦ Set.Ioo (-1 : ℝ) 1) ↦
              (q.2 : Fin n → ℝ) i :=
            (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
          exact (h1.mul h3).add h2
        · rintro ⟨r, x⟩ ⟨s, y⟩ h
          by_cases hrs : r = s
          · subst hrs
            refine Prod.ext rfl (Subtype.ext (funext fun i ↦ ?_))
            have h' := congrFun h i
            simp only [Pi.sub_apply, Pi.add_apply, Pi.one_apply] at h'
            exact mul_left_cancel₀ (ha r i).ne' (add_right_cancel h')
          · exfalso
            have hzr : (fun i ↦ (((c.1 r).hi i - (c.1 r).lo i) * x.1 i +
                ((c.1 r).hi i + (c.1 r).lo i - 1) + 1) / 2) ∈ (c.1 r).openBox :=
              Set.mem_univ_pi.2 fun i ↦ by
                obtain ⟨h1, h2⟩ := hkey r x.1 x.2 i
                constructor <;> linarith
            have hzs : (fun i ↦ (((c.1 r).hi i - (c.1 r).lo i) * x.1 i +
                ((c.1 r).hi i + (c.1 r).lo i - 1) + 1) / 2) ∈ (c.1 s).openBox :=
              Set.mem_univ_pi.2 fun i ↦ by
                have h' := congrFun h i
                simp only [Pi.sub_apply, Pi.add_apply, Pi.one_apply] at h'
                obtain ⟨h1, h2⟩ := hkey s y.1 y.2 i
                constructor <;> linarith
            exact Set.disjoint_left.1 (c.2 hrs) hzr hzs
        · intro U hU
          let H : Fin j → (Fin n → ℝ) ≃ₜ (Fin n → ℝ) := fun r ↦
            Homeomorph.piCongrRight fun i ↦
              affineHomeomorph ((c.1 r).hi i - (c.1 r).lo i)
                ((c.1 r).hi i + (c.1 r).lo i - 1) (ha r i).ne'
          have heq : (fun q : Fin j × (Set.univ.pi fun _ : Fin n ↦ Set.Ioo (-1 : ℝ) 1) ↦
              fun i ↦ ((c.1 q.1).hi - (c.1 q.1).lo, (c.1 q.1).hi + (c.1 q.1).lo - 1).1 i *
                (q.2 : Fin n → ℝ) i +
                ((c.1 q.1).hi - (c.1 q.1).lo, (c.1 q.1).hi + (c.1 q.1).lo - 1).2 i) '' U =
              ⋃ r, H r '' (Subtype.val '' ((fun x ↦ (r, x)) ⁻¹' U)) := by
            ext v
            simp only [Set.mem_image, Set.mem_iUnion, Set.mem_preimage]
            constructor
            · rintro ⟨⟨r, x⟩, hx, rfl⟩
              exact ⟨r, x.1, ⟨x, hx, rfl⟩, rfl⟩
            · rintro ⟨r, _, ⟨x, hx, rfl⟩, rfl⟩
              exact ⟨(r, x), hx, rfl⟩
          rw [heq]
          exact isOpen_iUnion fun r ↦ (H r).isOpenMap _
            (hbox.isOpenMap_subtype_val _ (hU.preimage (continuous_const.prodMk continuous_id)))
    · rintro ⟨ha, hmaps, hemb⟩
      have hb : ∀ r i, -1 ≤ (p r).2 i - (p r).1 i ∧ (p r).2 i + (p r).1 i ≤ 1 := by
        intro r i
        refine bounds _ _ (ha r i) fun t ht ↦ ?_
        have hx : (fun i' ↦ if i' = i then t else 0) ∈
            Set.univ.pi (fun _ : Fin n ↦ Set.Ioo (-1 : ℝ) 1) :=
          Set.mem_univ_pi.2 fun i' ↦ by
            split_ifs
            · exact ht
            · norm_num
        simpa using Set.mem_univ_pi.1 (hmaps r hx) i
      let c : Fin j → LittleCube n := fun r ↦
        ⟨fun i ↦ ((p r).2 i + 1 - (p r).1 i) / 2, fun i ↦ ((p r).1 i + (p r).2 i + 1) / 2,
          fun i ↦ by linarith [(hb r i).1], fun i ↦ by linarith [ha r i],
          fun i ↦ by linarith [(hb r i).2]⟩
      have pre : ∀ r (z : Fin n → ℝ), z ∈ (c r).openBox →
          ∃ x : Set.univ.pi (fun _ : Fin n ↦ Set.Ioo (-1 : ℝ) 1),
            (fun i ↦ (p r).1 i * (x : Fin n → ℝ) i + (p r).2 i) = fun i ↦ 2 * z i - 1 := by
        intro r z hz
        refine ⟨⟨fun i ↦ (2 * z i - 1 - (p r).2 i) / (p r).1 i, Set.mem_univ_pi.2 fun i ↦ ?_⟩,
          funext fun i ↦ ?_⟩
        · have h := Set.mem_univ_pi.1 hz i
          simp only [c, Set.mem_Ioo] at h ⊢
          rw [lt_div_iff₀ (ha r i), div_lt_iff₀ (ha r i)]
          constructor <;> linarith
        · have := (ha r i).ne'
          field_simp
          ring
      have hdisj : Pairwise fun r s ↦ Disjoint (c r).openBox (c s).openBox := by
        intro r s hrs
        refine Set.disjoint_left.2 fun z hzr hzs ↦ hrs ?_
        obtain ⟨x, hx⟩ := pre r z hzr
        obtain ⟨y, hy⟩ := pre s z hzs
        exact congrArg Prod.fst (hemb.injective (a₁ := (r, x)) (a₂ := (s, y)) (hx.trans hy.symm))
      refine ⟨⟨c, hdisj⟩, funext fun r ↦ Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)⟩ <;>
        simp only [c, Pi.sub_apply, Pi.add_apply, Pi.one_apply] <;> ring

/-- Comparison of the operad structure with Lurie's `tEₖ`: under Lurie's hypotheses (an integer
`k ≥ 0`), through the dictionary of `littleCubes_isEmbedding_rect` (the little cube `(lo, hi)`
is the rectilinear map `L(lo, hi) : x ↦ (hi − lo) x + (hi + lo − 1)` of `□ᵏ = (−1, 1)ᵏ`), the
unit of `littleCubes n`, `n = k`, is the identity embedding, the composite `γ(c; d₁, …, dₘ)` has
as its cube of index `(i, l)` the composite `L(cᵢ) ∘ L(dᵢₗ)` of rectilinear embeddings, and
relabelling along `e` puts the embedding of index `r` at index `e r` (this last is the
definition of `relabel` unfolded; it records the direction and tests no more). The source
names the operad without writing out `γ`, the unit or the symmetric action: it only says, its `n`
being the arity and not the `n` of `littleCubes n`, that
these spaces of rectilinear embeddings form an operad; here they are read as composition of
embeddings, the identity and the permutation of `S`.
See more: Lurie, Higher Algebra, Definition 5.1.0.1, pdf p. 758.
Catalogue: ht-con-little-n-cubes-operad. -/
theorem littleCubes_rect_operad (n : ℕ) :
    let L : LittleCube n → (Fin n → ℝ) → Fin n → ℝ := fun c x k ↦
      (c.hi k - c.lo k) * x k + (c.hi k + c.lo k - 1)
    (L ((littleCubes n).one.1 0) = id) ∧
    (∀ {m : ℕ} (js : Fin m → ℕ) (c : (littleCubes n).ops m)
      (d : ∀ i, (littleCubes n).ops (js i)) (i : Fin m) (l : Fin (js i)),
        L (((littleCubes n).comp js c d).1 (finSigmaFinEquiv ⟨i, l⟩)) =
          L (c.1 i) ∘ L ((d i).1 l)) ∧
    (∀ {m m' : ℕ} (e : Fin m ≃ Fin m') (c : (littleCubes n).ops m) (r : Fin m),
      ((littleCubes n).relabel e c).1 (e r) = c.1 r) := by
  intro L
  refine ⟨?_, fun js c d i l ↦ ?_, fun e c r ↦ ?_⟩
  · funext x k
    simp only [L, littleCubes, LittleCube.unit, Pi.zero_apply, Pi.one_apply, id]
    ring
  · funext x k
    have h : ((littleCubes n).comp js c d).1 (finSigmaFinEquiv ⟨i, l⟩) =
        (c.1 i).comp ((d i).1 l) := by
      change (match finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, l⟩) with
        | ⟨i, l⟩ => (c.1 i).comp ((d i).1 l)) = _
      rw [Equiv.symm_apply_apply]
    rw [h]
    simp only [L, LittleCube.comp, comp_apply]
    ring
  · change c.1 (e.symm (e r)) = c.1 r
    rw [Equiv.symm_apply_apply]

/-- The source's clause that `Rect(□ᵏ × S, □ᵏ)` is open in `(ℝ²ᵏ)ˢ` fails in Lean as we formalise it, by
coefficients: for `n ≥ 1`, `j ≥ 1` the range of the coefficient map
`c ↦ (hiᵣ − loᵣ, hiᵣ + loᵣ − 1)ᵣ` of `littleCubes_isEmbedding_rect` on `(littleCubes n).ops j`
is not open in `(ℝⁿ × ℝⁿ)ʲ`. The slabs `(r/j, (r + 1)/j)` in the first coordinate, `(0, 1)` in
the others, give a point of the range whose last cube has `a + b = 1` there, and raising every
`a` by `ε > 0` leaves the range, since each point of it has `a + b = 2 hi − 1 ≤ 1`. By
`littleCubes_isEmbedding_rect` that range is the set of coefficients of Lurie's
`Rect(□ⁿ × S, □ⁿ)`, so that coefficient set is not open in `(ℝⁿ × ℝⁿ)ʲ`.
The hypotheses `n ≥ 1`, `j ≥ 1` are not the source's: where `n = 0` or `j = 0` the space
`(ℝⁿ × ℝⁿ)ʲ` is a point and the range is open, so the clause holds there.
See more: Lurie, Higher Algebra, Definition 5.1.0.1, pdf p. 758.
Catalogue: ht-con-little-n-cubes-operad. -/
theorem littleCubes_rect_range_not_isOpen {n j : ℕ} (hn : 0 < n) (hj : 0 < j) :
    ¬ IsOpen (Set.range (fun c : (littleCubes n).ops j ↦ fun r ↦
      ((c.1 r).hi - (c.1 r).lo, (c.1 r).hi + (c.1 r).lo - 1))) := by
  intro hopen
  let i₀ : Fin n := ⟨0, hn⟩
  let r₀ : Fin j := ⟨j - 1, Nat.sub_lt hj one_pos⟩
  have hjR : (0 : ℝ) < j := Nat.cast_pos.2 hj
  have hr₀ : ((r₀ : ℕ) : ℝ) + 1 = j := by
    change ((j - 1 : ℕ) : ℝ) + 1 = j
    exact_mod_cast Nat.sub_add_cancel hj
  let slab : Fin j → LittleCube n := fun r ↦
    ⟨fun i ↦ if i = i₀ then ((r : ℕ) : ℝ) / j else 0,
      fun i ↦ if i = i₀ then (((r : ℕ) : ℝ) + 1) / j else 1,
      fun i ↦ by split_ifs <;> positivity,
      fun i ↦ by
        split_ifs
        · exact (div_lt_div_iff_of_pos_right hjR).2 (lt_add_one _)
        · exact one_pos,
      fun i ↦ by
        split_ifs
        · rw [div_le_one hjR]
          exact_mod_cast r.2
        · exact le_rfl⟩
  have hdisj : Pairwise fun r s ↦ Disjoint (slab r).openBox (slab s).openBox := by
    intro r s hrs
    refine Set.disjoint_left.2 fun z hr hs ↦ hrs ?_
    have h1 : ((r : ℕ) : ℝ) / j < z i₀ ∧ z i₀ < (((r : ℕ) : ℝ) + 1) / j := by
      simpa [slab] using Set.mem_univ_pi.1 hr i₀
    have h2 : ((s : ℕ) : ℝ) / j < z i₀ ∧ z i₀ < (((s : ℕ) : ℝ) + 1) / j := by
      simpa [slab] using Set.mem_univ_pi.1 hs i₀
    have a1 : ((r : ℕ) : ℝ) < (s : ℕ) + 1 :=
      (div_lt_div_iff_of_pos_right hjR).1 (h1.1.trans h2.2)
    have a2 : ((s : ℕ) : ℝ) < (r : ℕ) + 1 :=
      (div_lt_div_iff_of_pos_right hjR).1 (h2.1.trans h1.2)
    have b1 : (r : ℕ) < s + 1 := by exact_mod_cast a1
    have b2 : (s : ℕ) < r + 1 := by exact_mod_cast a2
    exact Fin.ext (by omega)
  let c₀ : (littleCubes n).ops j := ⟨slab, hdisj⟩
  let g : ℝ → Fin j → (Fin n → ℝ) × (Fin n → ℝ) := fun ε r ↦
    (fun i ↦ (slab r).hi i - (slab r).lo i + ε, (slab r).hi + (slab r).lo - 1)
  have hg : Continuous g :=
    continuous_pi fun r ↦ (continuous_pi fun i ↦ continuous_const.add continuous_id).prodMk
      continuous_const
  have hg0 : g 0 ∈ Set.range (fun c : (littleCubes n).ops j ↦ fun r ↦
      ((c.1 r).hi - (c.1 r).lo, (c.1 r).hi + (c.1 r).lo - 1)) :=
    ⟨c₀, funext fun r ↦ Prod.ext (funext fun i ↦ (add_zero _).symm) rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hopen.preimage hg) 0 hg0
  obtain ⟨c, hc⟩ : g (ε / 2) ∈ Set.range (fun c : (littleCubes n).ops j ↦ fun r ↦
      ((c.1 r).hi - (c.1 r).lo, (c.1 r).hi + (c.1 r).lo - 1)) :=
    hball (Metric.mem_ball.2 (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
      exact half_lt_self hε))
  have h1 : (c.1 r₀).hi i₀ - (c.1 r₀).lo i₀ = (slab r₀).hi i₀ - (slab r₀).lo i₀ + ε / 2 :=
    congrFun (congrArg Prod.fst (congrFun hc r₀)) i₀
  have h2 : (c.1 r₀).hi i₀ + (c.1 r₀).lo i₀ - 1 = (slab r₀).hi i₀ + (slab r₀).lo i₀ - 1 :=
    congrFun (congrArg Prod.snd (congrFun hc r₀)) i₀
  have h3 : (slab r₀).hi i₀ = 1 := by
    change (if i₀ = i₀ then (((r₀ : ℕ) : ℝ) + 1) / j else 1) = 1
    rw [if_pos rfl, hr₀, div_self hjR.ne']
  linarith [(c.1 r₀).hi_le_one i₀]

end LittleCubesSanity
