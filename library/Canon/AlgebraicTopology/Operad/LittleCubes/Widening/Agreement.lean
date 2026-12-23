import Canon.AlgebraicTopology.Operad.LittleCubes

namespace Operad.littleCubes

/-- Helper lemma: for `a > 0`, the map `t ↦ a t + b` sends `(-1, 1)` into `(-1, 1)` exactly when
`-1 ≤ b - a` and `b + a ≤ 1`. -/
theorem mapsTo_Ioo_iff {a b : ℝ} (ha : 0 < a) :
    (∀ t ∈ Set.Ioo (-1 : ℝ) 1, a * t + b ∈ Set.Ioo (-1 : ℝ) 1) ↔ -1 ≤ b - a ∧ b + a ≤ 1 := by
  constructor
  · intro h
    rw [← Set.Ioo_subset_Ioo_iff (by linarith : b - a < b + a)]
    intro y hy
    have ht : (y - b) / a ∈ Set.Ioo (-1 : ℝ) 1 :=
      ⟨by rw [lt_div_iff₀ ha]; linarith [hy.1], by rw [div_lt_iff₀ ha]; linarith [hy.2]⟩
    have e : a * ((y - b) / a) + b = y := by field_simp; ring
    rw [← e]; exact h _ ht
  · rintro ⟨h1, h2⟩ t ⟨ht1, ht2⟩
    constructor <;> nlinarith

/-- Helper lemma: a map `□ᵏ × S → □ᵏ`, `S = Fin j`, that is rectilinear on each component
`□ᵏ × {s}`, `(x, s) ↦ (a_{s,1} x₁ + b_{s,1}, …)` with all `a_{s,i} > 0`, is an open embedding
exactly when it is injective. -/
theorem isOpenEmbedding_iff_injective {k j : ℕ} (p : Fin j → (Fin k → ℝ) × (Fin k → ℝ))
    (hpos : ∀ r u, 0 < (p r).1 u)
    (hmap : ∀ z : (Set.univ.pi fun _ : Fin k ↦ Set.Ioo (-1 : ℝ) 1) × Fin j,
      (fun u ↦ (p z.2).1 u * z.1.1 u + (p z.2).2 u) ∈
        Set.univ.pi fun _ : Fin k ↦ Set.Ioo (-1 : ℝ) 1) :
    Topology.IsOpenEmbedding (Set.codRestrict
        (fun z : (Set.univ.pi fun _ : Fin k ↦ Set.Ioo (-1 : ℝ) 1) × Fin j ↦
          fun u ↦ (p z.2).1 u * z.1.1 u + (p z.2).2 u) _ hmap) ↔
      Function.Injective (fun z : (Set.univ.pi fun _ : Fin k ↦ Set.Ioo (-1 : ℝ) 1) × Fin j ↦
          fun u ↦ (p z.2).1 u * z.1.1 u + (p z.2).2 u) := by
  set C : Set (Fin k → ℝ) := Set.univ.pi fun _ : Fin k ↦ Set.Ioo (-1 : ℝ) 1 with hC
  set F : C × Fin j → Fin k → ℝ := fun z u ↦ (p z.2).1 u * z.1.1 u + (p z.2).2 u with hF
  have hCo : IsOpen C := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  constructor
  · intro h z z' hzz'
    exact h.injective (Subtype.ext hzz')
  · intro hinj
    have hcont : Continuous F := continuous_pi fun u ↦
      (((continuous_of_discreteTopology (f := fun s : Fin j ↦ (p s).1 u)).comp continuous_snd).mul
        ((continuous_apply u).comp (continuous_subtype_val.comp continuous_fst))).add
        ((continuous_of_discreteTopology (f := fun s : Fin j ↦ (p s).2 u)).comp continuous_snd)
    have hopen : IsOpenMap F := by
      intro U hU
      have hU' : F '' U = ⋃ s, (fun y u ↦ (y u - (p s).2 u) / (p s).1 u) ⁻¹'
          (Subtype.val '' {x : C | (x, s) ∈ U}) := by
        ext y
        simp only [Set.mem_image, Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨x, s⟩, hxU, rfl⟩
          refine ⟨s, x, hxU, funext fun u ↦ ?_⟩
          have := (hpos s u).ne'
          simp only [hF]; field_simp; ring
        · rintro ⟨s, x, hxU, hx⟩
          refine ⟨(x, s), hxU, funext fun u ↦ ?_⟩
          have := (hpos s u).ne'
          have hxu := congrFun hx u
          simp only [hF] at hxu ⊢
          rw [hxu]; field_simp; ring
      rw [hU']
      refine isOpen_iUnion fun s ↦ IsOpen.preimage ?_
        (hCo.isOpenMap_subtype_val _ (hU.preimage (Continuous.prodMk_left s)))
      exact continuous_pi fun u ↦ ((continuous_apply u).sub continuous_const).div_const _
    refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      (hcont.codRestrict _) (fun z z' h ↦ hinj (congrArg Subtype.val h)) (hopen.codRestrict _)

/-- Helper lemma: for `a > 0`, a map `□ᵏ × Fin j → ℝᵏ`, `(x, s) ↦ a_s x + b_s`, sends `□ᵏ × Fin j`
into `□ᵏ` exactly when `-1 ≤ b_{s,i} - a_{s,i}` and `b_{s,i} + a_{s,i} ≤ 1` for all `s`, `i`. -/
theorem mapsTo_cube_iff {k j : ℕ} (p : Fin j → (Fin k → ℝ) × (Fin k → ℝ))
    (hpos : ∀ r u, 0 < (p r).1 u) :
    (∀ z : (Set.univ.pi fun _ : Fin k ↦ Set.Ioo (-1 : ℝ) 1) × Fin j,
      (fun u ↦ (p z.2).1 u * z.1.1 u + (p z.2).2 u) ∈
        Set.univ.pi fun _ : Fin k ↦ Set.Ioo (-1 : ℝ) 1)
      ↔ ∀ r u, -1 ≤ (p r).2 u - (p r).1 u ∧ (p r).2 u + (p r).1 u ≤ 1 := by
  constructor
  · intro h r u
    refine (mapsTo_Ioo_iff (hpos r u)).1 fun t ht ↦ ?_
    have h0 : Function.update (0 : Fin k → ℝ) u t ∈
        Set.univ.pi fun _ : Fin k ↦ Set.Ioo (-1 : ℝ) 1 :=
      Set.mem_univ_pi.2 fun v ↦ by
        rcases eq_or_ne v u with rfl | hv
        · simpa using ht
        · rw [Function.update_of_ne hv]; norm_num
    simpa using Set.mem_univ_pi.1 (h (⟨_, h0⟩, r)) u
  · intro h z
    exact Set.mem_univ_pi.2 fun u ↦
      (mapsTo_Ioo_iff (hpos z.2 u)).2 (h z.2 u) _ (Set.mem_univ_pi.1 z.1.2 u)

/-- Helper lemma: for `a > 0`, the map `□ᵏ × Fin j → ℝᵏ`, `(x, s) ↦ a_s x + b_s`, is injective
exactly when the boxes `∏ᵢ ((b_{s,i} - a_{s,i} + 1)/2, (b_{s,i} + a_{s,i} + 1)/2)`, its images
moved to `(0, 1)ᵏ` by `y ↦ (y + 1)/2`, are pairwise disjoint. -/
theorem injective_iff_pairwise_disjoint {k j : ℕ} (p : Fin j → (Fin k → ℝ) × (Fin k → ℝ))
    (hpos : ∀ r u, 0 < (p r).1 u) :
    Function.Injective (fun z : (Set.univ.pi fun _ : Fin k ↦ Set.Ioo (-1 : ℝ) 1) × Fin j ↦
          fun u ↦ (p z.2).1 u * z.1.1 u + (p z.2).2 u) ↔
      Pairwise fun r s ↦ Disjoint
        (Set.univ.pi fun u ↦ Set.Ioo (((p r).2 u - (p r).1 u + 1) / 2)
          (((p r).2 u + (p r).1 u + 1) / 2))
        (Set.univ.pi fun u ↦ Set.Ioo (((p s).2 u - (p s).1 u + 1) / 2)
          (((p s).2 u + (p s).1 u + 1) / 2)) := by
  have mem : ∀ (x : Fin k → ℝ), x ∈ Set.univ.pi (fun _ : Fin k ↦ Set.Ioo (-1 : ℝ) 1) → ∀ r,
      (fun u ↦ ((p r).1 u * x u + (p r).2 u + 1) / 2) ∈
        Set.univ.pi fun u ↦ Set.Ioo (((p r).2 u - (p r).1 u + 1) / 2)
          (((p r).2 u + (p r).1 u + 1) / 2) := fun x hx r ↦
    Set.mem_univ_pi.2 fun u ↦ by
      have h := Set.mem_univ_pi.1 hx u
      have ha := hpos r u
      simp only [Set.mem_Ioo] at h ⊢
      constructor <;> nlinarith [h.1, h.2]
  constructor
  · intro hinj r s hrs
    refine Set.disjoint_left.2 fun y hy hy' ↦ hrs ?_
    have pre : ∀ q, y ∈ Set.univ.pi (fun u ↦ Set.Ioo (((p q).2 u - (p q).1 u + 1) / 2)
        (((p q).2 u + (p q).1 u + 1) / 2)) →
        ∃ x : Set.univ.pi (fun _ : Fin k ↦ Set.Ioo (-1 : ℝ) 1),
          (fun u ↦ (p q).1 u * x.1 u + (p q).2 u) = fun u ↦ 2 * y u - 1 := fun q hq ↦
      ⟨⟨fun u ↦ (2 * y u - 1 - (p q).2 u) / (p q).1 u, Set.mem_univ_pi.2 fun u ↦ by
        have h := Set.mem_univ_pi.1 hq u
        have ha := hpos q u
        simp only [Set.mem_Ioo] at h ⊢
        rw [lt_div_iff₀ ha, div_lt_iff₀ ha]; constructor <;> linarith [h.1, h.2]⟩,
        funext fun u ↦ by have := (hpos q u).ne'; field_simp; ring⟩
    obtain ⟨x, hx⟩ := pre r hy
    obtain ⟨x', hx'⟩ := pre s hy'
    exact congrArg Prod.snd (@hinj (x, r) (x', s) (hx.trans hx'.symm))
  · rintro hd ⟨x, r⟩ ⟨x', s⟩ hxx
    by_cases hrs : r = s
    · subst hrs
      refine Prod.ext (Subtype.ext (funext fun u ↦ ?_)) rfl
      have e := congrFun hxx u
      simp only at e
      exact mul_left_cancel₀ (hpos r u).ne' (by linarith)
    · exfalso
      have e : (fun u ↦ ((p r).1 u * x.1 u + (p r).2 u + 1) / 2) =
          fun u ↦ ((p s).1 u * x'.1 u + (p s).2 u + 1) / 2 := funext fun u ↦ by
        have e := congrFun hxx u
        simp only at e
        rw [e]
      exact Set.disjoint_left.1 (hd hrs) (mem x.1 x.2 r) (e ▸ mem x'.1 x'.2 s)

/-- A rectilinear map of the open cube `□ᵏ = (-1, 1)ᵏ` determines its constants: if
`x ↦ (a₁x₁ + b₁, …, aₖxₖ + bₖ)` and `x ↦ (a'₁x₁ + b'₁, …, a'ₖxₖ + b'ₖ)` agree on `□ᵏ`, then
`a = a'` and `b = b'`. So Lurie's rectilinear embeddings `□ᵏ × S → □ᵏ` correspond one to one with
their families of constants `(aₛ, bₛ)_{s ∈ S}`, the points of `(ℝ²ᵏ)^S` through which Lurie
topologises `Rect(□ᵏ × S, □ᵏ)`.
See more: Lurie, Higher Algebra, Definition 5.1.0.1. -/
theorem eq_of_eqOn_cube {k : ℕ} (a b a' b' : Fin k → ℝ)
    (h : ∀ x ∈ Set.univ.pi fun _ : Fin k ↦ Set.Ioo (-1 : ℝ) 1,
      (fun u ↦ a u * x u + b u) = fun u ↦ a' u * x u + b' u) :
    a = a' ∧ b = b' := by
  have h0 : (0 : Fin k → ℝ) ∈ Set.univ.pi fun _ : Fin k ↦ Set.Ioo (-1 : ℝ) 1 :=
    Set.mem_univ_pi.2 fun _ ↦ by norm_num
  have hb : b = b' := funext fun u ↦ by simpa using congrFun (h 0 h0) u
  refine ⟨funext fun u ↦ ?_, hb⟩
  have h1 : Function.update (0 : Fin k → ℝ) u (1 / 2) ∈
      Set.univ.pi fun _ : Fin k ↦ Set.Ioo (-1 : ℝ) 1 :=
    Set.mem_univ_pi.2 fun v ↦ by
      rcases eq_or_ne v u with rfl | hv
      · norm_num
      · rw [Function.update_of_ne hv]; norm_num
  have e := congrFun (h _ h1) u
  simp only [Function.update_self, hb] at e
  linarith

/-- Lurie's little `k`-cubes operad and this module's `littleCubes k` agree. Lurie, Higher Algebra,
Definition 5.1.0.1, defines the little `k`-cubes operad through the spaces
`Rect(□ᵏ × S, □ᵏ)` of rectilinear embeddings.

Here `Rect(□ᵏ × Fin j, □ᵏ)` is the set of coefficient families `(a_s, b_s)_{s : Fin j}` in
`(ℝᵏ × ℝᵏ)ʲ`, with all `a_{s,i} > 0`, whose map `(x, s) ↦ a_s x + b_s` sends `□ᵏ × Fin j` into `□ᵏ`
as an open embedding, with the subspace topology of `(ℝᵏ × ℝᵏ)ʲ`. The theorem gives
homeomorphisms `Rect(□ᵏ × Fin j, □ᵏ) ≃ₜ (littleCubes k).ops j` sending `(a, b)` to the little
cubes with corners `lo = (b - a + 1)/2`, `hi = (b + a + 1)/2`, whose inverse is
`a = hi - lo`, `b = hi + lo - 1`; under them `one` is the identity embedding, `comp` is the
composite of embeddings `f ∘ (g₁ ⊔ ⋯ ⊔ gₘ)` (the inputs indexed through `finSigmaFinEquiv`), and
`relabel e` is precomposition with `id × e⁻¹`.
See more: Lurie, Higher Algebra, Definition 5.1.0.1. -/
theorem exists_homeomorph_rect (k : ℕ) :
    ∃ h : ∀ j : ℕ, {p : Fin j → (Fin k → ℝ) × (Fin k → ℝ) // (∀ r u, 0 < (p r).1 u) ∧
        ∃ hmap : ∀ z : (Set.univ.pi fun _ : Fin k ↦ Set.Ioo (-1 : ℝ) 1) × Fin j,
          (fun u ↦ (p z.2).1 u * z.1.1 u + (p z.2).2 u) ∈
            Set.univ.pi fun _ : Fin k ↦ Set.Ioo (-1 : ℝ) 1,
          Topology.IsOpenEmbedding (Set.codRestrict
            (fun z : (Set.univ.pi fun _ : Fin k ↦ Set.Ioo (-1 : ℝ) 1) × Fin j ↦
              fun u ↦ (p z.2).1 u * z.1.1 u + (p z.2).2 u) _ hmap)} ≃ₜ
        (littleCubes k).ops j,
      (∀ j x r u, ((h j x).1 r).lo u = ((x.1 r).2 u - (x.1 r).1 u + 1) / 2 ∧
        ((h j x).1 r).hi u = ((x.1 r).2 u + (x.1 r).1 u + 1) / 2) ∧
      (∀ j c r u, (((h j).symm c).1 r).1 u = (c.1 r).hi u - (c.1 r).lo u ∧
        (((h j).symm c).1 r).2 u = (c.1 r).hi u + (c.1 r).lo u - 1) ∧
      (∀ r (t : Fin k → ℝ), (fun u ↦ (((h 1).symm (littleCubes k).one).1 r).1 u * t u +
        (((h 1).symm (littleCubes k).one).1 r).2 u) = t) ∧
      (∀ (m : ℕ) (js : Fin m → ℕ) (f : (littleCubes k).ops m)
        (g : ∀ i, (littleCubes k).ops (js i)) (i : Fin m) (l : Fin (js i)) (t : Fin k → ℝ),
        (fun u ↦
          (((h _).symm ((littleCubes k).comp js f g)).1 (finSigmaFinEquiv ⟨i, l⟩)).1 u * t u +
          (((h _).symm ((littleCubes k).comp js f g)).1 (finSigmaFinEquiv ⟨i, l⟩)).2 u) =
        fun u ↦ (((h m).symm f).1 i).1 u *
          ((((h (js i)).symm (g i)).1 l).1 u * t u + (((h (js i)).symm (g i)).1 l).2 u) +
          (((h m).symm f).1 i).2 u) ∧
      (∀ (m n : ℕ) (e : Fin m ≃ Fin n) (c : (littleCubes k).ops m),
        ((h n).symm ((littleCubes k).relabel e c)).1 = ((h m).symm c).1 ∘ e.symm) := by
  have h0 : Continuous fun c : LittleCube k ↦ (c.lo, c.hi) := continuous_induced_dom
  have hlo : Continuous fun c : LittleCube k ↦ c.lo := continuous_fst.comp h0
  have hhi : Continuous fun c : LittleCube k ↦ c.hi := continuous_snd.comp h0
  have hA : ∀ j (r : Fin j) u, Continuous fun p : Fin j → (Fin k → ℝ) × (Fin k → ℝ) ↦
      ((p r).2 u - (p r).1 u + 1) / 2 := fun j r u ↦ by fun_prop
  have hB : ∀ j (r : Fin j) u, Continuous fun p : Fin j → (Fin k → ℝ) × (Fin k → ℝ) ↦
      ((p r).2 u + (p r).1 u + 1) / 2 := fun j r u ↦ by fun_prop
  refine ⟨fun j ↦
    { toFun := fun x ↦ ⟨fun r ↦
          { lo := fun u ↦ ((x.1 r).2 u - (x.1 r).1 u + 1) / 2
            hi := fun u ↦ ((x.1 r).2 u + (x.1 r).1 u + 1) / 2
            zero_le_lo := fun u ↦ by
              linarith [((mapsTo_cube_iff x.1 x.2.1).1 x.2.2.fst r u).1]
            lo_lt_hi := fun u ↦ by linarith [x.2.1 r u]
            hi_le_one := fun u ↦ by
              linarith [((mapsTo_cube_iff x.1 x.2.1).1 x.2.2.fst r u).2] },
          (injective_iff_pairwise_disjoint x.1 x.2.1).1
            ((isOpenEmbedding_iff_injective x.1 x.2.1 x.2.2.fst).1 x.2.2.snd)⟩
      invFun := fun c ↦ ⟨fun r ↦ (fun u ↦ (c.1 r).hi u - (c.1 r).lo u,
          fun u ↦ (c.1 r).hi u + (c.1 r).lo u - 1), by
        let P : Fin j → (Fin k → ℝ) × (Fin k → ℝ) := fun r ↦
          (fun u ↦ (c.1 r).hi u - (c.1 r).lo u, fun u ↦ (c.1 r).hi u + (c.1 r).lo u - 1)
        have hpos : ∀ r u, 0 < (P r).1 u := fun r u ↦ sub_pos.2 ((c.1 r).lo_lt_hi u)
        have hmap := (mapsTo_cube_iff P hpos).2 fun r u ↦
            ⟨by simp only [P]; linarith [(c.1 r).zero_le_lo u],
              by simp only [P]; linarith [(c.1 r).hi_le_one u]⟩
        refine ⟨hpos, hmap, (isOpenEmbedding_iff_injective P hpos hmap).2
          ((injective_iff_pairwise_disjoint P hpos).2 fun r s hrs ↦ ?_)⟩
        have hbox : ∀ q, (Set.univ.pi fun u ↦
            Set.Ioo ((((c.1 q).hi u + (c.1 q).lo u - 1) - ((c.1 q).hi u - (c.1 q).lo u) + 1) / 2)
              ((((c.1 q).hi u + (c.1 q).lo u - 1) + ((c.1 q).hi u - (c.1 q).lo u) + 1) / 2)) =
            (c.1 q).openBox := fun q ↦ by
          simp only [LittleCube.openBox]
          congr 1; funext u; congr 1 <;> ring
        simp only
        rw [hbox r, hbox s]; exact c.2 hrs⟩
      left_inv := fun x ↦ Subtype.ext (funext fun r ↦ Prod.ext (funext fun u ↦ by ring)
        (funext fun u ↦ by ring))
      right_inv := fun c ↦ Subtype.ext (funext fun r ↦ LittleCube.ext (funext fun u ↦ by ring)
        (funext fun u ↦ by ring))
      continuous_toFun := Continuous.subtype_mk (continuous_pi fun r ↦ continuous_induced_rng.2
        ((continuous_pi fun u ↦ (hA j r u).comp continuous_subtype_val).prodMk
          (continuous_pi fun u ↦ (hB j r u).comp continuous_subtype_val))) _
      continuous_invFun := by
        refine Continuous.subtype_mk (continuous_pi fun r ↦ ?_) _
        have hc : Continuous fun c : (littleCubes k).ops j ↦ c.1 r :=
          (continuous_apply r).comp continuous_subtype_val
        have hh := fun u ↦ (continuous_apply u).comp (hhi.comp hc)
        have hl := fun u ↦ (continuous_apply u).comp (hlo.comp hc)
        exact (continuous_pi fun u ↦ (hh u).sub (hl u)).prodMk
          (continuous_pi fun u ↦ ((hh u).add (hl u)).sub continuous_const) },
    fun _ _ _ _ ↦ ⟨rfl, rfl⟩, fun _ _ _ _ ↦ ⟨rfl, rfl⟩, ?_, ?_, fun _ _ _ _ ↦ rfl⟩
  · intro r t
    funext u
    change ((1 : Fin k → ℝ) u - (0 : Fin k → ℝ) u) * t u +
      ((1 : Fin k → ℝ) u + (0 : Fin k → ℝ) u - 1) = t u
    simp
  · intro m js f g i l t
    funext u
    have hm : ((littleCubes k).comp js f g).1 (finSigmaFinEquiv ⟨i, l⟩) =
        (f.1 i).comp ((g i).1 l) := by
      change (match finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, l⟩) with
        | ⟨i, l⟩ => (f.1 i).comp ((g i).1 l)) = _
      rw [Equiv.symm_apply_apply]
    change ((((littleCubes k).comp js f g).1 (finSigmaFinEquiv ⟨i, l⟩)).hi u -
        (((littleCubes k).comp js f g).1 (finSigmaFinEquiv ⟨i, l⟩)).lo u) * t u +
      ((((littleCubes k).comp js f g).1 (finSigmaFinEquiv ⟨i, l⟩)).hi u +
        (((littleCubes k).comp js f g).1 (finSigmaFinEquiv ⟨i, l⟩)).lo u - 1) =
      ((f.1 i).hi u - (f.1 i).lo u) * ((((g i).1 l).hi u - ((g i).1 l).lo u) * t u +
        (((g i).1 l).hi u + ((g i).1 l).lo u - 1)) + ((f.1 i).hi u + (f.1 i).lo u - 1)
    rw [hm]
    simp only [LittleCube.comp]
    ring

end Operad.littleCubes
