import Canon.Geometry.Manifold.Bordism.PlanarDiagram.Framed

open Set

namespace GenericMap

namespace FramedFurtherChecks

/-- A map `A ⊕ B → A' ⊕ B` that is `f` on `A` and the identity on `B` misses exactly the image of
the sheets that `f` misses; so if `f` misses two, it misses two.
See more: Pstrągowski, Dualizable objects in bicategories, p. 55, prose.
Catalogue: qt-def-oriented-planar-diagram. -/
theorem ncard_compl_range_sum {A A' B : Type} (f : A → A') (φ : A ⊕ B → A' ⊕ B)
    (h1 : ∀ s, φ (.inl s) = .inl (f s)) (h2 : ∀ t, φ (.inr t) = .inr t)
    (hf : (range f)ᶜ.ncard = 2) : (range φ)ᶜ.ncard = 2 := by
  have e : (range φ)ᶜ = Sum.inl '' (range f)ᶜ := by
    ext x
    rcases x with a | t
    · constructor
      · intro h
        exact ⟨a, fun ⟨s, hs⟩ => h ⟨.inl s, by rw [h1, hs]⟩, rfl⟩
      · rintro ⟨a', ha', he⟩ ⟨y, hy⟩
        cases Sum.inl_injective he
        rcases y with s | t
        · rw [h1] at hy
          exact ha' ⟨s, Sum.inl_injective hy⟩
        · rw [h2] at hy
          exact Sum.inr_ne_inl hy
    · exact iff_of_false (fun h => h ⟨.inr t, h2 t⟩) (by
        rintro ⟨a, -, he⟩
        exact Sum.inl_ne_inr he)
  rw [e, ncard_image_of_injective _ Sum.inl_injective, hf]

/-- Crossing the fold `k` (bit `k` unset below, set above), the map
`A ⊕ Σ_{b k' = true} T k' → A ⊕ Σ_{b k' ∨ k' = k} T k'` that is the identity on `A` and on the other
pairs misses exactly the two sheets of `T k`.
See more: Pstrągowski, Dualizable objects in bicategories, p. 55, prose.
Catalogue: qt-def-oriented-planar-diagram. -/
theorem ncard_compl_range_sigma {A : Type} {n : ℕ} (T : Fin n → Type) (b : Fin n → Bool)
    (k : Fin n) (hb : b k = false) (hT : Nat.card (T k) = 2)
    (φ : A ⊕ (Σ k' : {k' // b k' = true}, T k') →
      A ⊕ (Σ k' : {k' // (b k' || decide (k' = k)) = true}, T k'))
    (h1 : ∀ s, φ (.inl s) = .inl s)
    (h2 : ∀ k' (h : b k' = true) t,
      φ (.inr ⟨⟨k', h⟩, t⟩) = .inr ⟨⟨k', by rw [h, Bool.true_or]⟩, t⟩) :
    (range φ)ᶜ.ncard = 2 := by
  have hk : (b k || decide (k = k)) = true := by rw [decide_eq_true rfl, Bool.or_true]
  let g : T k → A ⊕ (Σ k' : {k' // (b k' || decide (k' = k)) = true}, T k') :=
    fun t => .inr ⟨⟨k, hk⟩, t⟩
  have hg : Function.Injective g := fun t t' h =>
    eq_of_heq (Sigma.mk.inj_iff.1 (Sum.inr.inj h)).2
  have e : (range φ)ᶜ = range g := by
    ext x
    rcases x with s | ⟨⟨k', h'⟩, t⟩
    · refine iff_of_false (fun h => h ⟨.inl s, h1 s⟩) ?_
      rintro ⟨t, ht⟩
      exact Sum.inr_ne_inl ht
    · by_cases hkk : k' = k
      · subst hkk
        refine iff_of_true ?_ ⟨t, rfl⟩
        rintro ⟨y, hy⟩
        rcases y with s | ⟨⟨k'', h''⟩, t''⟩
        · rw [h1] at hy
          exact Sum.inl_ne_inr hy
        · rw [h2] at hy
          have h3 : k'' = k' := congrArg Subtype.val (Sigma.mk.inj_iff.1 (Sum.inr.inj hy)).1
          subst h3
          rw [hb] at h''
          exact Bool.false_ne_true h''
      · have hb' : b k' = true := by simpa [hkk] using h'
        refine iff_of_false (fun h => h ⟨.inr ⟨⟨k', hb'⟩, t⟩, h2 k' hb' t⟩) ?_
        rintro ⟨t'', ht⟩
        exact hkk (congrArg Subtype.val (Sigma.mk.inj_iff.1 (Sum.inr.inj ht)).1).symm
  rw [e, ncard_range_of_injective hg, hT]

/-- At every wall of a local model of `n` crossing folds, or of a cusp crossed by `n` folds, exactly
two sheets above the wall lie outside the range of the wall inclusion `incl w`.
See more: Pstrągowski, Dualizable objects in bicategories, p. 55, prose.
Catalogue: qt-def-oriented-planar-diagram. -/
theorem ncard_compl_range_incl_of_kind (L : LocalSheetData) (hL : L.kind ≠ .swallowtail)
    (w : L.Wall) : (range (L.incl w))ᶜ.ncard = 2 := by
  cases L with
  | folds F =>
    obtain ⟨k, b, hb⟩ := w
    exact ncard_compl_range_sigma F.T b k hb (F.card_T k) _ (fun _ => rfl) (fun _ _ _ => rfl)
  | cusp c T card_T =>
    rcases w with ⟨j, b⟩ | ⟨k, r, hr⟩
    · refine ncard_compl_range_sum (![c.i₀, c.i₁] j) _ (fun _ => rfl) (fun _ => rfl) ?_
      fin_cases j
      · exact c.ncard₀
      · exact c.ncard₁
    · exact ncard_compl_range_sigma T r.2 k hr (card_T k) _ (fun _ => rfl) (fun _ _ _ => rfl)
  | swallowtail sw => exact absurd rfl hL

/-- At each of the three arcs `i₀, i₁, i₂` of a swallowtail, between `S` and `S''`, exactly two
sheets of `S''` lie outside the range of the wall inclusion.
See more: Pstrągowski, Dualizable objects in bicategories, p. 55, prose.
Catalogue: qt-def-oriented-planar-diagram. -/
theorem ncard_compl_range_incl_swallowtail {S S'' : Type} (sw : SwallowtailSheetData S S'')
    (j : Fin 3) : (range ((LocalSheetData.swallowtail sw).incl (.inl j)))ᶜ.ncard = 2 := by
  show (range (![sw.c₀₁.i₀, sw.c₀₁.i₁, sw.c₁₂.i₁] j))ᶜ.ncard = 2
  fin_cases j
  · exact sw.c₀₁.ncard₀
  · exact sw.c₀₁.ncard₁
  · exact sw.c₁₂.ncard₁

/-- A map `A ⊕ B → A' ⊕ B` that is an injective map `f` on `A` and the identity on `B` is
injective. -/
theorem injective_sum {A A' B : Type} (f : A → A') (hf : Function.Injective f)
    (φ : A ⊕ B → A' ⊕ B) (h1 : ∀ s, φ (.inl s) = .inl (f s)) (h2 : ∀ t, φ (.inr t) = .inr t) :
    Function.Injective φ := by
  rintro (s | t) (s' | t') h
  · rw [h1, h1] at h
    rw [hf (Sum.inl.inj h)]
  · rw [h1, h2] at h
    exact absurd h Sum.inl_ne_inr
  · rw [h2, h1] at h
    exact absurd h Sum.inr_ne_inl
  · rw [h2, h2] at h
    rw [Sum.inr.inj h]

/-- Crossing the fold `k`, the map `A ⊕ Σ_{b k' = true} T k' → A ⊕ Σ_{b k' ∨ k' = k} T k'`
that is the identity on `A` and on the pairs is injective. -/
theorem injective_sigma {A : Type} {n : ℕ} (T : Fin n → Type) (b : Fin n → Bool) (k : Fin n)
    (φ : A ⊕ (Σ k' : {k' // b k' = true}, T k') →
      A ⊕ (Σ k' : {k' // (b k' || decide (k' = k)) = true}, T k'))
    (h1 : ∀ s, φ (.inl s) = .inl s)
    (h2 : ∀ k' (h : b k' = true) t,
      φ (.inr ⟨⟨k', h⟩, t⟩) = .inr ⟨⟨k', by rw [h, Bool.true_or]⟩, t⟩) :
    Function.Injective φ := by
  rintro (s | ⟨⟨k₁, h₁⟩, t₁⟩) (s' | ⟨⟨k₂, h₂⟩, t₂⟩) h
  · rw [h1, h1] at h
    rw [Sum.inl.inj h]
  · rw [h1, h2] at h
    exact absurd h Sum.inl_ne_inr
  · rw [h2, h1] at h
    exact absurd h Sum.inr_ne_inl
  · rw [h2, h2] at h
    have h' := Sum.inr.inj h
    obtain rfl : k₁ = k₂ := congrArg Subtype.val (Sigma.mk.inj_iff.1 h').1
    rw [eq_of_heq (Sigma.mk.inj_iff.1 h').2]

/-- At every wall of a local model of `n` crossing folds, or of a cusp crossed by `n` folds, the
wall inclusion `incl w` is injective. -/
theorem injective_incl_of_kind (L : LocalSheetData) (hL : L.kind ≠ .swallowtail) (w : L.Wall) :
    Function.Injective (L.incl w) := by
  cases L with
  | folds F =>
    obtain ⟨k, b, hb⟩ := w
    exact injective_sigma F.T b k _ (fun _ => rfl) (fun _ _ _ => rfl)
  | cusp c T card_T =>
    rcases w with ⟨j, b⟩ | ⟨k, r, hr⟩
    · refine injective_sum (![c.i₀, c.i₁] j) ?_ _ (fun _ => rfl) (fun _ => rfl)
      fin_cases j
      · exact c.injective₀
      · exact c.injective₁
    · exact injective_sigma T r.2 k _ (fun _ => rfl) (fun _ _ _ => rfl)
  | swallowtail sw => exact absurd rfl hL

end FramedFurtherChecks

end GenericMap
