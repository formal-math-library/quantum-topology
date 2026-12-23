import Canon.Topology.Category.DeltaGenerated.Quillen.Fibre

/-!
# Loops in the base of a fibration with a contractible total space

Let the total space of a Serre fibration contract to a point of a fibre `F`. The contraction moves
each point of `F` along a loop in the base, so a loop `Iᵐ → F` has a suspension `Iᵐ⁺¹ → B`. Every
loop `Iᵐ⁺¹ → B` is homotopic to a suspension, and the suspension of a loop is homotopic to a
constant loop only if the loop itself is.

## Main definitions and results

* `ComplementaryLemmas.ConeFibration`: the fibrations and contractions, with
  `ComplementaryLemmas.ConeFibration.suspension`.
* `ComplementaryLemmas.ConeFibration.exists_homotopic`, `ComplementaryLemmas.ConeFibration.homotopic_const`: the
  two statements about loops.
-/

open DeltaGeneratedQuillen Topology unitInterval

namespace ComplementaryLemmas

variable {F E B : Type*} [TopologicalSpace F] [TopologicalSpace E] [TopologicalSpace B]

variable (F E B) in
/-- A Serre fibration with a fibre and a contraction of the total space to a point of the fibre. -/
structure ConeFibration where
  /-- The fibration. -/
  proj : C(E, B)
  /-- The inclusion of the fibre. -/
  incl : C(F, E)
  /-- The contraction. -/
  contract : C(E × I, E)
  /-- The point of the fibre. -/
  point : F
  isSerreFibration : IsSerreFibration proj
  isEmbedding : IsEmbedding incl
  proj_incl (f : F) : proj (incl f) = proj (incl point)
  exists_incl {e : E} (he : proj e = proj (incl point)) : ∃ f, incl f = e
  contract_zero (e : E) : contract (e, 0) = incl point
  contract_one (e : E) : contract (e, 1) = e
  contract_point (t : I) : contract (incl point, t) = incl point

namespace ConeFibration

variable (c : ConeFibration F E B) {m : ℕ}

/-- The loops in the base along which the contraction moves the points of the fibre. -/
def suspension (f : F) (t : I) : B :=
  c.proj (c.contract (c.incl f, t))

/-- A family of points of the fibre, as a family in the fibre. -/
theorem exists_family {Z : Type*} [TopologicalSpace Z] (g : C(Z, E))
    (hg : ∀ z, c.proj (g z) = c.proj (c.incl c.point)) :
    ∃ f : C(Z, F), ∀ z, c.incl (f z) = g z := by
  choose f hf using fun z => c.exists_incl (hg z)
  exact ⟨⟨f, c.isEmbedding.continuous_iff.2 (g.continuous.congr fun z => (hf z).symm)⟩, hf⟩

theorem snoc_mem_boundary {x : Fin m → I} {t : I}
    (h : x ∈ Cube.boundary (Fin m) ∨ t = 0 ∨ t = 1) :
    (Fin.snoc x t : Fin (m + 1) → I) ∈ Cube.boundary (Fin (m + 1)) := by
  rcases h with ⟨i, hi⟩ | h
  · exact ⟨i.castSucc, by simpa using hi⟩
  · exact ⟨Fin.last m, by simpa using h⟩

theorem continuous_snoc :
    Continuous fun z : (Fin m → I) × I => (Fin.snoc z.1 z.2 : Fin (m + 1) → I) :=
  continuous_pi fun i => by
    induction i using Fin.lastCases with
    | last => simpa using continuous_snd
    | cast i => simpa [Function.comp_def] using (continuous_apply i).comp continuous_fst

theorem init_mem_boundary {t : Fin (m + 1) → I} (h : t ∈ Cube.boundary (Fin (m + 1))) :
    Fin.init t ∈ Cube.boundary (Fin m) ∨ t (Fin.last m) = 0 ∨ t (Fin.last m) = 1 := by
  obtain ⟨i, hi⟩ := h
  induction i using Fin.lastCases with
  | last => exact Or.inr hi
  | cast i => exact Or.inl ⟨i, hi⟩

variable {b : B} (hb : c.proj (c.incl c.point) = b)

include hb

/-- Every loop in the base is homotopic to the suspension of a loop in the fibre. -/
theorem exists_homotopic (p : GenLoop (Fin (m + 1)) B b) :
    ∃ q : GenLoop (Fin m) F c.point, ∀ p' : GenLoop (Fin (m + 1)) B b,
      (∀ t, p' t = c.suspension (q (Fin.init t)) (t (Fin.last m))) → GenLoop.Homotopic p p' := by
  obtain ⟨G, hG₀, hGb, hG⟩ := exists_lift_rel c.isSerreFibration m (.const _ (c.incl c.point))
    (.const _ (c.incl c.point)) (p.1.comp ⟨_, continuous_snoc⟩) (fun _ => rfl)
    (fun x => (p.2 _ (snoc_mem_boundary (Or.inr (Or.inl rfl)))).trans hb.symm)
    fun x t => (p.2 _ (snoc_mem_boundary (Or.inl x.2))).trans hb.symm
  have hG' (x t) : c.proj (G (x, t)) = p (Fin.snoc x t) := DFunLike.congr_fun hG (x, t)
  obtain ⟨q, hq⟩ := c.exists_family (G.comp ((ContinuousMap.id _).prodMk (.const _ 1)))
    fun x => (hG' x 1).trans ((p.2 _ (snoc_mem_boundary (Or.inr (Or.inr rfl)))).trans hb.symm)
  have hq' (x) : c.incl (q x) = G (x, 1) := hq x
  refine ⟨⟨q, fun x hx => c.isEmbedding.injective ((hq' x).trans (hGb ⟨x, hx⟩ 1))⟩,
    fun p' hp' => ⟨?_⟩⟩
  let α (s t : I) : I := Set.projIcc 0 1 zero_le_one (max (t : ℝ) (2 * s - 1))
  let β (s t : I) : I := Set.projIcc 0 1 zero_le_one (max (t : ℝ) (1 - 2 * s))
  have hα : Continuous fun z : I × I => α z.1 z.2 := continuous_projIcc.comp (by fun_prop)
  have hβ : Continuous fun z : I × I => β z.1 z.2 := continuous_projIcc.comp (by fun_prop)
  have h₀ (s : I) : α s 0 = 0 ∨ β s 0 = 0 := by
    rcases le_total (s : ℝ) (1 / 2) with h | h
    · exact Or.inl (Set.projIcc_of_le_left _ (max_le le_rfl (by linarith)))
    · exact Or.inr (Set.projIcc_of_le_left _ (max_le le_rfl (by linarith)))
  have e₀ (t : I) {x : ℝ} (hx : x = -1) : Set.projIcc 0 1 zero_le_one (max (t : ℝ) x) = t := by
    rw [max_eq_left (by linarith [t.2.1]), Set.projIcc_val]
  have e₁ (t : I) {x : ℝ} (hx : x = 1) : Set.projIcc 0 1 zero_le_one (max (t : ℝ) x) = 1 :=
    Set.projIcc_of_right_le _ (hx ▸ le_max_right _ _)
  have h₁ (s : I) : α s 1 = 1 ∧ β s 1 = 1 :=
    ⟨Set.projIcc_of_right_le _ (le_max_left _ _), Set.projIcc_of_right_le _ (le_max_left _ _)⟩
  let Φ : C(I × (Fin (m + 1) → I), B) :=
    ⟨fun z => c.proj (c.contract (G (Fin.init z.2, α z.1 (z.2 (Fin.last m))),
      β z.1 (z.2 (Fin.last m)))), by
      have hl : Continuous fun z : I × (Fin (m + 1) → I) => (z.1, z.2 (Fin.last m)) := by fun_prop
      have hi : Continuous fun z : I × (Fin (m + 1) → I) => Fin.init z.2 :=
        continuous_pi fun i => (continuous_apply i.castSucc).comp continuous_snd
      exact c.proj.continuous.comp (c.contract.continuous.comp
        ((G.continuous.comp (hi.prodMk (hα.comp hl))).prodMk (hβ.comp hl)))⟩
  have hΦ (s : I) (t) (ht : t ∈ Cube.boundary (Fin (m + 1))) : Φ (s, t) = b := by
    rw [← hb]
    rcases init_mem_boundary ht with h | h | h
    · exact congrArg c.proj ((congrArg (fun e => c.contract (e, _)) (hGb ⟨_, h⟩ _)).trans
        (c.contract_point _))
    · change c.proj (c.contract (G (_, α s (t (Fin.last m))), β s (t (Fin.last m)))) = _
      rw [h]
      rcases h₀ s with h | h
      · rw [h, hG₀]
        exact congrArg c.proj (c.contract_point _)
      · rw [h, c.contract_zero]
    · change c.proj (c.contract (G (_, α s (t (Fin.last m))), β s (t (Fin.last m)))) = _
      rw [h, (h₁ s).1, (h₁ s).2, c.contract_one, ← hq', c.proj_incl]
  refine { Φ with
    map_zero_left := fun t => ?_
    map_one_left := fun t => ?_
    prop' := fun s t ht => (hΦ s t ht).trans (p.2 t ht).symm }
  · change c.proj (c.contract (G (_, α 0 (t (Fin.last m))), β 0 (t (Fin.last m)))) = _
    rw [show α 0 _ = _ from e₀ _ (by norm_num), show β 0 _ = 1 from e₁ _ (by norm_num),
      c.contract_one, hG', Fin.snoc_init_self]
    rfl
  · change c.proj (c.contract (G (_, α 1 (t (Fin.last m))), β 1 (t (Fin.last m)))) = _
    rw [show α 1 _ = 1 from e₁ _ (by norm_num), show β 1 _ = _ from e₀ _ (by norm_num), ← hq']
    exact (hp' t).symm

/-- If the suspension of a loop is homotopic to a constant loop, so is the loop itself. -/
theorem homotopic_const (q : GenLoop (Fin m) F c.point) (p' : GenLoop (Fin (m + 1)) B b)
    (hp' : ∀ t, p' t = c.suspension (q (Fin.init t)) (t (Fin.last m)))
    (h : GenLoop.Homotopic p' GenLoop.const) : GenLoop.Homotopic q GenLoop.const := by
  obtain ⟨N⟩ := h
  have hN (s : I) (t : Fin (m + 1) → I) (ht : t ∈ Cube.boundary (Fin (m + 1))) : N (s, t) = b :=
    (N.eq_fst s ht).trans (p'.2 t ht)
  let A : Set (openBox (m + 1)) := {z | z.1.1 (Fin.last m) = 0}
  let A' : Set (openBox (m + 1)) :=
    {z | z.1.1 (Fin.last m) = 1 ∨ z.1.2 = 0 ∨ Fin.init z.1.1 ∈ Cube.boundary (Fin m)}
  have hi : Continuous fun z : openBox (m + 1) => Fin.init z.1.1 :=
    continuous_pi fun i => (continuous_apply i.castSucc).comp
      (continuous_fst.comp continuous_subtype_val)
  have hl : Continuous fun z : openBox (m + 1) => z.1.1 (Fin.last m) :=
    (continuous_apply (Fin.last m)).comp (continuous_fst.comp continuous_subtype_val)
  have hs : Continuous fun z : openBox (m + 1) => z.1.2 :=
    continuous_snd.comp continuous_subtype_val
  obtain ⟨u, hu, hu'⟩ := exists_glue (A := A) (B := A') (isClosed_eq hl continuous_const)
    ((isClosed_eq hl continuous_const).union ((isClosed_eq hs continuous_const).union
      ((isClosed_boundary m).preimage hi)))
    (fun z => by
      rcases z.2 with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · rcases init_mem_boundary h with h | h | h
        · exact Or.inr (Or.inr (Or.inr h))
        · exact Or.inl h
        · exact Or.inr (Or.inl h))
    ⟨fun z => c.contract (c.incl (q (Fin.init z.1.1.1)), z.1.1.2), by
      have h1 := (c.incl.continuous.comp (q.1.continuous.comp hi)).prodMk hs
      exact c.contract.continuous.comp (h1.comp continuous_subtype_val)⟩
    (.const _ (c.incl c.point)) (fun z hz hz' => by
      rcases hz' with h | h | h
      · exact absurd (h.symm.trans hz) one_ne_zero
      · change c.contract (c.incl (q (Fin.init z.1.1)), z.1.2) = c.incl c.point
        rw [h, c.contract_zero]
      · change c.contract (c.incl (q.1 (Fin.init z.1.1)), z.1.2) = c.incl c.point
        rw [q.2 _ h, c.contract_point])
  have hu₀ (z) (hz : z ∈ A) : u z = c.contract (c.incl (q (Fin.init z.1.1)), z.1.2) := hu ⟨z, hz⟩
  have hu₁ (z) (hz : z ∈ A') : u z = c.incl c.point := hu' ⟨z, hz⟩
  obtain ⟨L, hL, hLN⟩ := exists_lift_openBox c.isSerreFibration (m + 1) u
    (N.toContinuousMap.comp ⟨fun z => (z.1 (Fin.last m), Fin.snoc (Fin.init z.1) z.2), by
      have h1 : Continuous fun z : (Fin (m + 1) → I) × I => Fin.init z.1 :=
        continuous_pi fun i => (continuous_apply i.castSucc).comp continuous_fst
      exact ((continuous_apply _).comp continuous_fst).prodMk
        (continuous_snoc.comp (h1.prodMk continuous_snd))⟩) (fun z => by
      change N (z.1.1 (Fin.last m), Fin.snoc (Fin.init z.1.1) z.1.2) = c.proj (u z)
      by_cases hz : z ∈ A
      · rw [hu₀ z hz, show z.1.1 (Fin.last m) = 0 from hz]
        refine (N.map_zero_left _).trans ((hp' _).trans ?_)
        rw [Fin.init_snoc, Fin.snoc_last]
        rfl
      · have hz' : z ∈ A' := by
          rcases z.2 with h | h
          · exact Or.inr (Or.inl h)
          · rcases init_mem_boundary h with h | h | h
            · exact Or.inr (Or.inr h)
            · exact absurd h hz
            · exact Or.inl h
        rw [hu₁ z hz', hb]
        rcases hz' with h | h | h
        · rw [h]
          exact N.map_one_left _
        · exact hN _ _ (snoc_mem_boundary (Or.inr (Or.inl h)))
        · exact hN _ _ (snoc_mem_boundary (Or.inl h)))
  have hL' (x s) : c.proj (L (Fin.snoc x s, 1)) = c.proj (c.incl c.point) := by
    rw [hb]
    exact (DFunLike.congr_fun hLN (Fin.snoc x s, 1)).trans
      (hN _ _ (snoc_mem_boundary (Or.inr (Or.inr rfl))))
  have hu₂ (x) (s : I) (hx : x ∈ Cube.boundary (Fin m) ∨ s = 1) :
      L (Fin.snoc x s, 1) = c.incl c.point := by
    refine (hL ⟨(_, 1), Or.inr (snoc_mem_boundary (hx.imp_right Or.inr))⟩).trans (hu₁ _ ?_)
    rcases hx with h | h
    · refine Or.inr (Or.inr ?_)
      exact (Fin.init_snoc (α := fun _ => I) s x).symm ▸ h
    · exact Or.inl ((Fin.snoc_last (α := fun _ => I) s x).trans h)
  obtain ⟨r, hr⟩ := c.exists_family (L.comp (((⟨_, continuous_snoc⟩ : C(_, _)).comp
    ContinuousMap.prodSwap).prodMk (.const _ 1))) fun z => hL' z.2 z.1
  refine ⟨{ r with
    map_zero_left := fun x => c.isEmbedding.injective ((hr _).trans ?_)
    map_one_left := fun x => c.isEmbedding.injective ((hr _).trans ?_)
    prop' := fun s x hx => c.isEmbedding.injective ((hr _).trans ?_) }⟩
  · refine (hL ⟨(Fin.snoc x 0, 1), Or.inr (snoc_mem_boundary (Or.inr (Or.inl rfl)))⟩).trans
      ((hu₀ _ (Fin.snoc_last (α := fun _ => I) 0 x)).trans ((c.contract_one _).trans ?_))
    exact congrArg (fun y => c.incl (q y)) (Fin.init_snoc (α := fun _ => I) 0 x)
  · exact hu₂ x 1 (Or.inr rfl)
  · exact (hu₂ x s (Or.inl hx)).trans (congrArg c.incl (q.2 x hx)).symm

end ConeFibration

end ComplementaryLemmas
