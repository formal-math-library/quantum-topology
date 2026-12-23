import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsFoldGrid
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsMix

/-!
# The rule of folded discs

Over a map of folded grids the planar discs of one radius are allowed when the disc of a negative
point is the mirror image in the horizontal axis of that of the positive one, cells sharing a
target increase horizontally along antidiagonals, inner cells increase vertically along the
coordinates and stay below the axis when sent to the fold, and cells on the fold lie on the axis.
These conditions are convex, closed under composition, and met by small discs near the centre.

## Main definitions

* `Canon.FoldGrid.Spaced`
* `Canon.FoldGrid.foldRule`
-/

open CategoryTheory
open scoped unitInterval

namespace Canon.FoldGrid

variable {X Y Z : FoldGrid}

/-- Centres of one radius placed as a fold over a map of folded grids. -/
structure Spaced (f : X ⟶ Y) (c : X.Point → EuclideanSpace ℝ (Fin 2)) (r : ℝ) : Prop where
  mirror : ∀ q h t, f.toFun q = some t →
    c (neg q h) 0 = c (pos q) 0 ∧ c (neg q h) 1 = -c (pos q) 1
  spaced_fst : ∀ q q' t, q ≠ q' → q.1.1 ≤ q'.1.1 → q'.1.2 ≤ q.1.2 → f.toFun q = some t →
    f.toFun q' = some t → c (pos q) 0 + 2 * r ≤ c (pos q') 0
  spaced_snd : ∀ q q' t t', q ≠ q' → q.1 ∈ X.inner → q'.1 ∈ X.inner → q.1 ≤ q'.1 →
    f.toFun q = some t → f.toFun q' = some t' → (t = t' ∨ t.1 ∉ Y.inner ∧ t'.1 ∉ Y.inner) →
    c (pos q) 1 + 2 * r ≤ c (pos q') 1
  below : ∀ q t, q.1 ∈ X.inner → f.toFun q = some t → t.1 ∉ Y.inner → c (pos q) 1 + 2 * r ≤ 0
  on_fold : ∀ q t, q.1 ∉ X.inner → f.toFun q = some t → c (pos q) 1 = 0

/-- Two points with one target, of which the first is the positive point of a cell below the
other in both coordinates or shares its cell. -/
theorem Spaced.gap_snd {f : X ⟶ Y} (q q' : X.Cell) (hle : q.1 ≤ q'.1) (hq : q.1 ∈ X.inner)
    (hne : q ≠ q') {t : Y.Cell} (e : f.toFun q = some t) (e' : f.toFun q' = some t)
    (p p' : X.Point) (hp : p.1.1 = q) (hp' : p'.1.1 = q') (he : pointMap f p = pointMap f p') :
    (∀ c r, Spaced f c r → 0 ≤ r → c p 1 + 2 * r ≤ c p' 1) ∨
      ∀ c r, Spaced f c r → 0 ≤ r → c p' 1 + 2 * r ≤ c p 1 := by
  rcases eq_pos_or_eq_neg p with rp | ⟨hp₁, rp⟩ <;>
    rcases eq_pos_or_eq_neg p' with rp' | ⟨hp₂, rp'⟩ <;>
      rw [rp, rp'] at he ⊢ <;> subst hp hp'
  · by_cases ht : t.1 ∈ Y.inner
    · exact Or.inl fun c r h _ ↦
        h.spaced_snd _ _ t t hne hq (f.fold _ _ e' ht) hle e e' (Or.inl rfl)
    · by_cases hq' : p'.1.1.1 ∈ X.inner
      · exact Or.inl fun c r h _ ↦
          h.spaced_snd _ _ t t hne hq hq' hle e e' (Or.inl rfl)
      · exact Or.inl fun c r h _ ↦ by
          linarith [h.below _ t hq e ht, h.on_fold _ t hq' e']
  · have ht : t.1 ∉ Y.inner := fun ht ↦ by
      rw [pointMap_pos, e, pointMap_neg f _ hp₂ e', dif_pos ht, Option.map_some] at he
      exact nomatch congrArg (fun w : Option Y.Point ↦ w.map fun x ↦ x.1.2) he
    exact Or.inl fun c r h hr ↦ by
      linarith [h.below _ t hq e ht, h.below _ t hp₂ e' ht, (h.mirror _ hp₂ t e').2]
  · have ht : t.1 ∉ Y.inner := fun ht ↦ by
      rw [pointMap_pos, e', pointMap_neg f _ hp₁ e, dif_pos ht, Option.map_some] at he
      exact nomatch congrArg (fun w : Option Y.Point ↦ w.map fun x ↦ x.1.2) he
    by_cases hq' : p'.1.1.1 ∈ X.inner
    · exact Or.inr fun c r h hr ↦ by
        linarith [h.below _ t hq e ht, h.below _ t hq' e' ht, (h.mirror _ hp₁ t e).2]
    · exact Or.inr fun c r h hr ↦ by
        linarith [h.below _ t hq e ht, h.on_fold _ t hq' e', (h.mirror _ hp₁ t e).2]
  · exact Or.inr fun c r h _ ↦ by
      linarith [h.spaced_snd _ _ t t hne hq hp₂ hle e e' (Or.inl rfl), (h.mirror _ hp₁ t e).2,
        (h.mirror _ hp₂ t e').2]

/-- Distinct points with one target are separated along a coordinate, in an order fixed by the
map. -/
theorem Spaced.exists_gap {f : X ⟶ Y} (p p' : X.Point) (hne : p ≠ p') {w : Y.Point}
    (e : pointMap f p = some w) (e' : pointMap f p' = some w) :
    ∃ k, (∀ c r, Spaced f c r → 0 ≤ r → c p k + 2 * r ≤ c p' k) ∨
      ∀ c r, Spaced f c r → 0 ≤ r → c p' k + 2 * r ≤ c p k := by
  have hq := exists_of_pointMap_eq_some e
  have hq' := exists_of_pointMap_eq_some e'
  by_cases heq : p.1.1 = p'.1.1
  · rcases eq_pos_or_eq_neg p with rp | ⟨hp, rp⟩ <;>
      rcases eq_pos_or_eq_neg p' with rp' | ⟨hp', rp'⟩
    · exact absurd (rp.trans (heq ▸ rp'.symm)) hne
    · have ht : w.1.1.1 ∉ Y.inner := fun ht ↦ by
        have := e.trans e'.symm
        rw [rp, rp', pointMap_pos, hq, pointMap_neg f _ hp' hq', dif_pos ht, Option.map_some] at this
        exact nomatch congrArg (fun w : Option Y.Point ↦ w.map fun x ↦ x.1.2) this
      refine ⟨1, Or.inl fun c r h hr ↦ ?_⟩
      rw [rp, rp', heq]
      linarith [h.below _ _ hp' hq' ht, (h.mirror _ hp' _ hq').2]
    · have ht : w.1.1.1 ∉ Y.inner := fun ht ↦ by
        have := e.trans e'.symm
        rw [rp, rp', pointMap_pos, hq', pointMap_neg f _ hp hq, dif_pos ht, Option.map_some] at this
        exact nomatch congrArg (fun w : Option Y.Point ↦ w.map fun x ↦ x.1.2) this
      refine ⟨1, Or.inr fun c r h hr ↦ ?_⟩
      rw [rp, rp', ← heq]
      linarith [h.below _ _ hp hq ht, (h.mirror _ hp _ hq).2]
    · refine absurd (rp.trans (Eq.trans ?_ rp'.symm)) hne
      exact Subtype.ext (Prod.ext heq rfl)
  · have hfst : ∀ x : X.Point, f.toFun x.1.1 = some w.1.1 →
        ∀ c r, Spaced f c r → c x 0 = c (pos x.1.1) 0 := fun x hx c r h ↦ by
      rcases eq_pos_or_eq_neg x with rx | ⟨hx', rx⟩ <;> conv_lhs => rw [rx]
      exact (h.mirror _ hx' _ hx).1
    have anti : p.1.1.1.1 ≤ p'.1.1.1.1 ∧ p'.1.1.1.2 ≤ p.1.1.1.2 ∨
        p'.1.1.1.1 ≤ p.1.1.1.1 ∧ p.1.1.1.2 ≤ p'.1.1.1.2 ∨
        p.1.1.1 ≤ p'.1.1.1 ∨ p'.1.1.1 ≤ p.1.1.1 := by
      simp only [Prod.le_def]
      omega
    by_cases h₁ : p.1.1.1.1 ≤ p'.1.1.1.1 ∧ p'.1.1.1.2 ≤ p.1.1.1.2
    · refine ⟨0, Or.inl fun c r h _ ↦ ?_⟩
      rw [hfst p hq c r h, hfst p' hq' c r h]
      exact h.spaced_fst _ _ _ heq h₁.1 h₁.2 hq hq'
    by_cases h₂ : p'.1.1.1.1 ≤ p.1.1.1.1 ∧ p.1.1.1.2 ≤ p'.1.1.1.2
    · refine ⟨0, Or.inr fun c r h _ ↦ ?_⟩
      rw [hfst p hq c r h, hfst p' hq' c r h]
      exact h.spaced_fst _ _ _ (Ne.symm heq) h₂.1 h₂.2 hq' hq
    have hinner : p.1.1.1 ∈ X.inner ∨ p'.1.1.1 ∈ X.inner := by
      by_contra hc
      push Not at hc
      exact (antidiagonal _ _ hc.1 hc.2).elim h₁ h₂
    rcases anti with h | h | h | h
    · exact absurd h h₁
    · exact absurd h h₂
    · exact ⟨1, Spaced.gap_snd _ _ h (hinner.elim id fun hi ↦ X.inner_mono _ p.1.1.2 _ hi h)
        heq hq hq' p p' rfl rfl (e.trans e'.symm)⟩
    · exact ⟨1, (Spaced.gap_snd _ _ h (hinner.elim (fun hi ↦ X.inner_mono _ p'.1.1.2 _ hi h) id)
        (Ne.symm heq) hq' hq p' p rfl rfl (e'.trans e.symm)).symm⟩

theorem Spaced.congr {f : X ⟶ Y} {c c' : X.Point → EuclideanSpace ℝ (Fin 2)} {r r' : ℝ}
    (h : Spaced f c r) (hc : ∀ p, f.toFun p.1.1 ≠ none → c' p = c p)
    (hr : ∀ q, f.toFun q ≠ none → r' = r) : Spaced f c' r' := by
  have ne : ∀ {q t}, f.toFun q = some t → f.toFun q ≠ none := fun e ↦ by simp [e]
  refine ⟨fun q hq t e ↦ ?_, fun q q' t hne h₁ h₂ e e' ↦ ?_,
    fun q q' t t' hne hq hq' hle e e' ht ↦ ?_, fun q t hq e ht ↦ ?_, fun q t hq e ↦ ?_⟩
  · rw [hc _ (ne e), hc _ (ne e)]
    exact h.mirror q hq t e
  · rw [hc _ (ne e), hc _ (ne e'), hr q (ne e)]
    exact h.spaced_fst q q' t hne h₁ h₂ e e'
  · rw [hc _ (ne e), hc _ (ne e'), hr q (ne e)]
    exact h.spaced_snd q q' t t' hne hq hq' hle e e' ht
  · rw [hc _ (ne e), hr q (ne e)]
    exact h.below q t hq e ht
  · rw [hc _ (ne e)]
    exact h.on_fold q t hq e

theorem Spaced.mix {f : X ⟶ Y} {c c' : X.Point → EuclideanSpace ℝ (Fin 2)} {r r' : ℝ}
    (h : Spaced f c r) (h' : Spaced f c' r') (t : I) :
    Spaced f (fun p ↦ (1 - (t : ℝ)) • c p + (t : ℝ) • c' p)
      ((1 - (t : ℝ)) * r + (t : ℝ) * r') := by
  have h₁ : 0 ≤ 1 - (t : ℝ) := sub_nonneg.2 t.2.2
  have h₂ : 0 ≤ (t : ℝ) := t.2.1
  refine ⟨fun q hq s e ↦ ?_, fun q q' s hne a b e e' ↦ ?_,
    fun q q' s s' hne hq hq' hle e e' hs ↦ ?_, fun q s hq e hs ↦ ?_, fun q s hq e ↦ ?_⟩ <;>
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  · rw [(h.mirror q hq s e).1, (h'.mirror q hq s e).1, (h.mirror q hq s e).2,
      (h'.mirror q hq s e).2]
    exact ⟨rfl, by ring⟩
  · nlinarith [h.spaced_fst q q' s hne a b e e', h'.spaced_fst q q' s hne a b e e']
  · nlinarith [h.spaced_snd q q' s s' hne hq hq' hle e e' hs,
      h'.spaced_snd q q' s s' hne hq hq' hle e e' hs]
  · nlinarith [h.below q s hq e hs, h'.below q s hq e hs]
  · rw [h.on_fold q s hq e, h'.on_fold q s hq e]
    ring

/-- Folds compose: the outer centres move the inner ones scaled by the outer radius. -/
theorem Spaced.comp {f : X ⟶ Y} {g : Y ⟶ Z} {c e : X.Point → EuclideanSpace ℝ (Fin 2)}
    {d : Y.Point → EuclideanSpace ℝ (Fin 2)} {r R : ℝ}
    (hc : Spaced f c r) (hd : Spaced g d R)
    (he : ∀ p w, pointMap f p = some w → g.toFun w.1.1 ≠ none → e p = d w + R • c p)
    (hb : ∀ p, f.toFun p.1.1 ≠ none → ∀ k, |c p k| + r ≤ 1)
    (hR : ∀ t, g.toFun t ≠ none → 0 ≤ R) :
    Spaced (f ≫ g) e (R * r) := by
  have split : ∀ {q u}, (f ≫ g).toFun q = some u →
      ∃ t, f.toFun q = some t ∧ g.toFun t = some u := fun h ↦ Option.bind_eq_some_iff.1 h
  have epos : ∀ {q t u}, f.toFun q = some t → g.toFun t = some u →
      ∀ k, e (pos q) k = d (pos t) k + R * c (pos q) k := fun {q t u} hq ht k ↦ by
    rw [he (pos q) (pos t) (by rw [pointMap_pos, hq]; rfl) (by simp [ht])]
    rfl
  have bound : ∀ {q t}, f.toFun q = some t → ∀ k,
      c (pos q) k + r ≤ 1 ∧ -1 ≤ c (pos q) k - r := fun {q t} hq k ↦ by
    have := hb (pos q) (by simp [hq]) k
    constructor <;> linarith [le_abs_self (c (pos q) k), neg_le_abs (c (pos q) k)]
  refine ⟨fun q hq u h ↦ ?_, fun q q' u hne h₁ h₂ h h' ↦ ?_,
    fun q q' u u' hne hq hq' hle h h' hu ↦ ?_, fun q u hq h hu ↦ ?_, fun q u hq h ↦ ?_⟩
  · obtain ⟨t, ha, hb'⟩ := split h
    obtain ⟨m₀, m₁⟩ := hc.mirror q hq t ha
    have hw := pointMap_neg f q hq ha
    by_cases ht : t.1 ∈ Y.inner
    · rw [dif_pos ht] at hw
      obtain ⟨n₀, n₁⟩ := hd.mirror t ht u hb'
      rw [he _ _ hw (by simp [hb']), epos ha hb', epos ha hb']
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, m₀, m₁, n₀, n₁]
      exact ⟨trivial, by ring⟩
    · rw [dif_neg ht] at hw
      rw [he _ _ hw (by simp [hb']), epos ha hb', epos ha hb']
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, m₀, m₁,
        hd.on_fold t u ht hb']
      exact ⟨trivial, by ring⟩
  · obtain ⟨t, ha, hb₁⟩ := split h
    obtain ⟨t', ha', hb₂⟩ := split h'
    have hR₀ := hR t (by simp [hb₁])
    rw [epos ha hb₁, epos ha' hb₂]
    by_cases ht : t = t'
    · subst ht
      nlinarith [hc.spaced_fst q q' t hne h₁ h₂ ha ha']
    · nlinarith [hd.spaced_fst t t' u ht (f.mono_fst _ _ _ _ ha ha' h₁)
        (f.mono_snd _ _ _ _ ha' ha h₂) hb₁ hb₂, bound ha 0, bound ha' 0]
  · obtain ⟨t, ha, hb₁⟩ := split h
    obtain ⟨t', ha', hb₂⟩ := split h'
    have hR₀ := hR t (by simp [hb₁])
    have htle : t.1 ≤ t'.1 := Prod.le_def.2
      ⟨f.mono_fst _ _ _ _ ha ha' (Prod.le_def.1 hle).1,
        f.mono_snd _ _ _ _ ha ha' (Prod.le_def.1 hle).2⟩
    rw [epos ha hb₁, epos ha' hb₂]
    by_cases ht : t = t'
    · subst ht
      nlinarith [hc.spaced_snd q q' t t hne hq hq' hle ha ha' (Or.inl rfl)]
    by_cases hi' : t'.1 ∈ Y.inner
    · nlinarith [hd.spaced_snd t t' u u' ht (Y.inner_mono _ t.2 _ hi' htle) hi' htle hb₁ hb₂ hu,
        bound ha 1, bound ha' 1]
    have hu' : u'.1 ∉ Z.inner := fun hz ↦ hi' (g.fold _ _ hb₂ hz)
    by_cases hi : t.1 ∈ Y.inner
    · have huz : u.1 ∉ Z.inner := hu.elim (fun e' ↦ e' ▸ hu') And.left
      nlinarith [hd.below t u hi hb₁ huz, hd.on_fold t' u' hi' hb₂, bound ha 1, bound ha' 1]
    · nlinarith [hc.spaced_snd q q' t t' hne hq hq' hle ha ha' (Or.inr ⟨hi, hi'⟩),
        hd.on_fold t u hi hb₁, hd.on_fold t' u' hi' hb₂]
  · obtain ⟨t, ha, hb₁⟩ := split h
    have hR₀ := hR t (by simp [hb₁])
    rw [epos ha hb₁]
    by_cases hi : t.1 ∈ Y.inner
    · nlinarith [hd.below t u hi hb₁ hu, bound ha 1]
    · nlinarith [hc.below q t hq ha hi, hd.on_fold t u hi hb₁]
  · obtain ⟨t, ha, hb₁⟩ := split h
    rw [epos ha hb₁, hc.on_fold q t hq ha,
      hd.on_fold t u (fun hi ↦ hq (f.fold _ _ ha hi)) hb₁]
    ring

/-- A configuration over a map of folded grids which is a fold of one radius. -/
structure IsFolded (f : X ⟶ Y) (φ : RectilinearFamily 2 (count.obj X) (count.obj Y) 0) :
    Prop where
  map_eq : φ.map = count.map f
  exists_spaced : ∀ s, ∃ r, (∀ i, φ.map.toFun i ≠ none → φ.radius i s = r) ∧
    Spaced f (fun p ↦ φ.centre (X.index p) s) r

theorem IsFolded.map_index {f : X ⟶ Y} {φ : RectilinearFamily 2 (count.obj X) (count.obj Y) 0}
    (h : IsFolded f φ) (p : X.Point) :
    φ.map.toFun (X.index p) = (pointMap f p).map Y.index := by
  rw [h.map_eq, count_map_toFun]

theorem IsFolded.map_ne_none {f : X ⟶ Y} {φ : RectilinearFamily 2 (count.obj X) (count.obj Y) 0}
    (h : IsFolded f φ) (p : X.Point) :
    φ.map.toFun (X.index p) ≠ none ↔ f.toFun p.1.1 ≠ none := by
  rw [h.map_eq]
  exact count_map_ne_none f p

theorem isFolded_id (X : FoldGrid) :
    IsFolded (𝟙 X) (RectilinearFamily.id 2 (count.obj X) 0) where
  map_eq := (count.map_id X).symm
  exists_spaced _ := ⟨1, fun _ _ ↦ rfl,
    { mirror := fun _ _ _ _ ↦ ⟨rfl, (neg_zero (G := ℝ)).symm⟩
      spaced_fst := fun _ _ _ hne _ _ h h' ↦
        absurd ((Option.some.inj h).trans (Option.some.inj h').symm) hne
      spaced_snd := fun _ _ _ _ hne hq _ _ h h' ht ↦ ht.elim
        (fun e ↦ absurd ((Option.some.inj h).trans (e.trans (Option.some.inj h').symm)) hne)
        (fun e ↦ absurd ((Option.some.inj h) ▸ hq) e.1)
      below := fun _ _ hq h ht ↦ absurd ((Option.some.inj h) ▸ hq) ht
      on_fold := fun _ _ _ _ ↦ rfl }⟩

theorem IsFolded.comp {f : X ⟶ Y} {g : Y ⟶ Z}
    {φ : RectilinearFamily 2 (count.obj X) (count.obj Y) 0}
    {ψ : RectilinearFamily 2 (count.obj Y) (count.obj Z) 0}
    (hφ : IsFolded f φ) (hψ : IsFolded g ψ) : IsFolded (f ≫ g) (φ.comp ψ) where
  map_eq := by
    show φ.map ≫ ψ.map = _
    rw [hφ.map_eq, hψ.map_eq, ← count.map_comp]
  exists_spaced s := by
    obtain ⟨r, hr, hc⟩ := hφ.exists_spaced s
    obtain ⟨R, hR, hd⟩ := hψ.exists_spaced s
    refine ⟨R * r, fun i hi ↦ ?_, hc.comp hd (fun p w hp hw ↦ ?_) (fun p hp k ↦ ?_) fun t ht ↦ ?_⟩
    · obtain ⟨j, k, hj, hk⟩ := RectilinearFamily.exists_of_comp_ne_none hi
      rw [(φ.comp_apply ψ hj hk s).2, hR j (by simp [hk]), hr i (by simp [hj])]
    · obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 ((hψ.map_ne_none w).2 hw)
      have hj : φ.map.toFun (X.index p) = some (Y.index w) := by
        rw [hφ.map_index, hp]
        rfl
      show (φ.comp ψ).centre (X.index p) s = _
      rw [(φ.comp_apply ψ hj hk s).1, hR (Y.index w) (by simp [hk])]
    · rw [← hr (X.index p) ((hφ.map_ne_none p).2 hp)]
      exact φ.abs_centre_le _ ((hφ.map_ne_none p).2 hp) s k
    · rw [← hR (Y.index (pos t)) ((hψ.map_ne_none _).2 ht)]
      exact (ψ.radius_pos _ s).le

theorem IsFolded.exists_mix {f : X ⟶ Y} {φ φ' : RectilinearFamily 2 (count.obj X) (count.obj Y) 0}
    (h : IsFolded f φ) (h' : IsFolded f φ') (t : I) :
    ∃ χ, IsFolded f χ ∧ ∀ i s,
      χ.centre i s = (1 - (t : ℝ)) • φ.centre i s + (t : ℝ) • φ'.centre i s ∧
        χ.radius i s = (1 - (t : ℝ)) * φ.radius i s + (t : ℝ) * φ'.radius i s := by
  have hm : φ'.map = φ.map := h'.map_eq.trans h.map_eq.symm
  obtain ⟨χ, hχ, e⟩ := φ.exists_mix φ' hm (fun i j hne hi hij s ↦ by
    obtain ⟨p, rfl⟩ := X.index.surjective i
    obtain ⟨p', rfl⟩ := X.index.surjective j
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1
      (mt (pointMap_eq_none_iff f p).1 ((h.map_ne_none p).1 hi))
    have hw' : pointMap f p' = some w := by
      rw [h.map_index, h.map_index, hw] at hij
      obtain ⟨w', hw₁, hw₂⟩ := Option.map_eq_some_iff.1 hij.symm
      rw [hw₁, Y.index.injective hw₂]
    obtain ⟨r, hr, hc⟩ := h.exists_spaced s
    obtain ⟨r', hr', hc'⟩ := h'.exists_spaced s
    have hj : φ.map.toFun (X.index p') ≠ none := hij ▸ hi
    have hi' : φ'.map.toFun (X.index p) ≠ none := by rw [hm]; exact hi
    have hj' : φ'.map.toFun (X.index p') ≠ none := by rw [hm]; exact hj
    have a₁ := hr _ hi
    have a₂ := hr _ hj
    have b₁ := hr' _ hi'
    have b₂ := hr' _ hj'
    have hr₀ : 0 ≤ r := a₁ ▸ (φ.radius_pos _ s).le
    have hr₀' : 0 ≤ r' := b₁ ▸ (φ'.radius_pos _ s).le
    obtain ⟨k, hk⟩ := Spaced.exists_gap p p' (fun e ↦ hne (congrArg X.index e)) hw hw'
    refine ⟨k, hk.imp (fun hk ↦ ?_) fun hk ↦ ?_⟩ <;>
    · have := hk _ r hc hr₀
      have := hk _ r' hc' hr₀'
      unfold RectilinearFamily.Before
      constructor <;> linarith) t
  refine ⟨χ, ⟨hχ.trans h.map_eq, fun s ↦ ?_⟩, e⟩
  obtain ⟨r, hr, hc⟩ := h.exists_spaced s
  obtain ⟨r', hr', hc'⟩ := h'.exists_spaced s
  refine ⟨_, fun i hi ↦ ?_, (hc.mix hc' t).congr (fun p _ ↦ (e _ s).1) fun _ _ ↦ rfl⟩
  rw [hχ] at hi
  rw [(e i s).2, hr i hi, hr' i (by rw [hm]; exact hi)]

/-- The diagonal coordinates of the points, below the axis off the fold. -/
noncomputable def spot (X : FoldGrid) (δ : ℝ) (N : ℕ) (p : X.Point) :
    EuclideanSpace ℝ (Fin 2) :=
  let v : ℝ := δ * ((p.1.1.1.1 : ℝ) + p.1.1.1.2 - 2 * N - 1)
  WithLp.toLp 2 ![δ * ((p.1.1.1.1 : ℝ) - p.1.1.1.2),
    if p.1.1.1 ∈ X.inner then cond p.1.2 v (-v) else 0]

theorem spaced_spot (f : X ⟶ Y) {δ : ℝ} (hδ : 0 < δ) {N : ℕ}
    (hN : ∀ q : X.Cell, q.1.1 + q.1.2 ≤ 2 * N) : Spaced f (X.spot δ N) (δ / 4) := by
  refine ⟨fun q hq t _ ↦ ?_, fun q q' t hne h₁ h₂ _ _ ↦ ?_,
    fun q q' t t' hne hq hq' hle _ _ _ ↦ ?_, fun q t hq _ _ ↦ ?_, fun q t hq _ ↦ ?_⟩
  · simp [spot, hq]
  · have h : (q.1.1 : ℝ) + q'.1.2 + 1 ≤ q'.1.1 + q.1.2 := by
      have : q.1 ≠ q'.1 := fun e ↦ hne (Subtype.ext e)
      rw [ne_eq, Prod.ext_iff, not_and_or] at this
      exact_mod_cast (by omega : q.1.1 + q'.1.2 + 1 ≤ q'.1.1 + q.1.2)
    simp only [spot, Matrix.cons_val_zero]
    nlinarith
  · have h : (q.1.1 : ℝ) + q.1.2 + 1 ≤ q'.1.1 + q'.1.2 := by
      have : q.1 ≠ q'.1 := fun e ↦ hne (Subtype.ext e)
      rw [ne_eq, Prod.ext_iff, not_and_or] at this
      have := Prod.le_def.1 hle
      exact_mod_cast (by omega : q.1.1 + q.1.2 + 1 ≤ q'.1.1 + q'.1.2)
    simp only [spot, Matrix.cons_val_one, Matrix.cons_val_fin_one, if_pos hq, if_pos hq', cond_true]
    nlinarith
  · have h : (q.1.1 : ℝ) + q.1.2 ≤ 2 * N := by exact_mod_cast hN q
    simp only [spot, Matrix.cons_val_one, Matrix.cons_val_fin_one, if_pos hq, cond_true]
    nlinarith
  · simp [spot, hq]

theorem exists_isFolded (f : X ⟶ Y) : ∃ φ, IsFolded f φ := by
  let N := ∑ q ∈ X.cells, (q.1 + q.2)
  let δ : ℝ := 1 / (8 * N + 4)
  have hδ : 0 < δ := by positivity
  have hN : ∀ q : X.Cell, q.1.1 + q.1.2 ≤ N := fun q ↦
    Finset.single_le_sum (f := fun q : ℕ × ℕ ↦ q.1 + q.2) (fun _ _ ↦ Nat.zero_le _) q.2
  have hN₂ : ∀ q : X.Cell, q.1.1 + q.1.2 ≤ 2 * N := fun q ↦ by have := hN q; omega
  have hc := spaced_spot f hδ hN₂
  obtain ⟨φ, hφ, e⟩ := RectilinearFamily.exists_ofValues (count.map f)
    (fun i ↦ X.spot δ N (X.index.symm i)) (r := δ / 4) (by positivity) (fun i hi ↦ by
    generalize X.index.symm i = p
    have h : (p.1.1.1.1 : ℝ) + p.1.1.1.2 ≤ N := by exact_mod_cast hN p.1.1
    have h₁ : (0 : ℝ) ≤ (p.1.1.1.1 : ℝ) := Nat.cast_nonneg _
    have h₂ : (0 : ℝ) ≤ (p.1.1.1.2 : ℝ) := Nat.cast_nonneg _
    have hsum : δ * (8 * N + 4) = 1 := one_div_mul_cancel (by positivity)
    refine (add_le_add_left SmallGrid.norm_le_sum _).trans ?_
    rw [Fin.sum_univ_two]
    have a₀ : |X.spot δ N p 0| ≤ δ * N := by
      simp only [spot, Matrix.cons_val_zero]
      rw [abs_le]
      constructor <;> nlinarith
    have a₁ : |X.spot δ N p 1| ≤ δ * (2 * N + 1) := by
      simp only [spot, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [abs_le]
      split_ifs
      · cases p.1.2 <;> simp only [cond_true, cond_false] <;> constructor <;> nlinarith
      · constructor <;> nlinarith
    nlinarith)
    fun i j hne hi hij ↦ by
      obtain ⟨p, rfl⟩ := X.index.surjective i
      obtain ⟨p', rfl⟩ := X.index.surjective j
      rw [count_map_toFun] at hi hij
      rw [count_map_toFun] at hij
      obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (mt Option.map_eq_none_iff.2 hi)
      have hw' : pointMap f p' = some w := by
        rw [hw] at hij
        obtain ⟨w', hw₁, hw₂⟩ := Option.map_eq_some_iff.1 hij.symm
        rw [hw₁, Y.index.injective hw₂]
      obtain ⟨k, hk⟩ := Spaced.exists_gap p p' (fun e ↦ hne (congrArg X.index e)) hw hw'
      simp only [Equiv.symm_apply_apply]
      exact ⟨k, hk.imp (fun hk ↦ hk _ _ hc (by positivity)) fun hk ↦ hk _ _ hc (by positivity)⟩
  refine ⟨φ, hφ, fun s ↦ ⟨δ / 4, fun i hi ↦ (e i s (hφ ▸ hi)).2, hc.congr (fun p hp ↦ ?_)
    fun _ _ ↦ rfl⟩⟩
  exact (e (X.index p) s ((count_map_ne_none f p).2 hp)).1.trans
    (congrArg _ (X.index.symm_apply_apply p))

/-- **Folded discs** are a rule over folded grids. -/
noncomputable def foldRule : LittleDiscs.DiscRule 2 count where
  Allowed f φ := IsFolded f φ
  map_eq h := h.map_eq
  id_mem := isFolded_id
  comp_mem h h' := h.comp h'
  mix_mem h h' t := h.exists_mix h' t
  exists_mem := exists_isFolded

end Canon.FoldGrid
