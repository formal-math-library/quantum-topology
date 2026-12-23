import Canon.FactorizationHomology.Grid
import Canon.Lemmas.FactorizationHomology.FramedOperadCubes

/-!
# Rectilinear embeddings of cubes by their coefficients

The coefficients of a rectilinear embedding of cubes in cubes, the embedding with given
coefficients, and the embedding in a slot of a morphism of families.

## Main definitions and results

* `ChainFactorization.rectPart`, `ChainFactorization.rectTarget`: a rectilinear embedding, cube
  by cube.
* `ChainFactorization.ofRectData`: the embedding with given target cubes and rectilinear maps.
* `ChainFactorization.slotEmb`: the embedding in a slot with a given index.
-/

universe w

open CategoryTheory FactorizationHomology InfinityCat Topology

noncomputable section

namespace ChainFactorization

variable {d : ℕ}

/-! ### Rectilinear embeddings by their coefficients -/

variable {n k l m : ℕ}

/-- The cube of the target into which a rectilinear embedding sends a cube of the source. -/
def rectTarget (e : Emb1 (Sum.inl k : Piece n) (Sum.inl l)) (c : Fin k) : Fin l :=
  (e.map (c, Cube.const 0 (by norm_num))).1

/-- The coefficients on one cube of a rectilinear embedding, read off from the image of the
centre and the end of its path there. -/
def rectCoeffs (e : Emb1 (Sum.inl k : Piece n) (Sum.inl l)) (c : Fin k) :
    (Fin n → ℝ) × (Fin n → ℝ) :=
  ((e.path ((c, Cube.const 0 (by norm_num)), 1) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (fun _ => 1),
    (e.map (c, Cube.const 0 (by norm_num))).2.1)

/-- Where a rectilinear embedding is `ρ` on a cube, into the cube `c'`, its target is `c'` and
its coefficients are those of `ρ`. -/
theorem rectCoeffs_eq (e : Emb1 (Sum.inl k : Piece n) (Sum.inl l)) (he : e.IsRect) {c : Fin k}
    {c' : Fin l} {ρ : RectMap n} (h : ∀ y : Cube n, e.map (c, y) = (c', ρ.apply y)) :
    rectTarget e c = c' ∧ rectCoeffs e c = ρ.1 := by
  refine ⟨congrArg Prod.fst (h _), Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩
  · exact (congrArg (fun u : GLn n => (u : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (fun _ => 1) i)
      (he.2 c c' ρ h _ 1)).trans ((RectMap.twist_apply_one ρ _ i).trans (mul_one _))
  · refine (congrArg (fun p : Fin l × Cube n => p.2.1 i) (h (Cube.const 0 (by norm_num)))).trans ?_
    change ρ.scale i * 0 + ρ.shift i = _
    rw [mul_zero, zero_add]
    rfl

/-- The rectilinear map that a rectilinear embedding is on one cube. -/
def rectPart (e : Emb1 (Sum.inl k : Piece n) (Sum.inl l)) (he : e.IsRect) (c : Fin k) :
    RectMap n :=
  ⟨rectCoeffs e c, fun i => by
    obtain ⟨c', ρ, h⟩ := he.1.exists_rectMap c
    rw [(rectCoeffs_eq e he h).2]
    exact ρ.2 i⟩

/-- A rectilinear embedding is, on each cube, `rectPart` into the cube `rectTarget`. -/
theorem map_eq_rectPart (e : Emb1 (Sum.inl k : Piece n) (Sum.inl l)) (he : e.IsRect) (c : Fin k)
    (y : Cube n) : e.map (c, y) = (rectTarget e c, (rectPart e he c).apply y) := by
  obtain ⟨c', ρ, h⟩ := he.1.exists_rectMap c
  obtain ⟨h₁, h₂⟩ := rectCoeffs_eq e he h
  have hp : rectPart e he c = ρ := Subtype.ext h₂
  rw [h y, h₁, hp]

/-- The target cube is locally constant on the space of embeddings. -/
theorem continuous_rectTarget (c : Fin k) :
    Continuous fun e : Emb1 (Sum.inl k : Piece n) (Sum.inl l) => rectTarget e c :=
  continuous_fst.comp ((continuous_eval_const _).comp (Emb1.continuous_map _ _))

/-- The coefficients on a cube depend continuously on a rectilinear embedding. -/
theorem continuous_rectPart (c : Fin k) :
    Continuous fun e : {e : Emb1 (Sum.inl k : Piece n) (Sum.inl l) // e.IsRect} =>
      rectPart e.1 e.2 c := by
  refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
  · exact (continuous_eval_const (fun _ : Fin n => (1 : ℝ))).comp (Units.continuous_val.comp
      ((continuous_eval_const _).comp ((Emb1.continuous_path _ _).comp continuous_subtype_val)))
  · exact continuous_subtype_val.comp (continuous_snd.comp
      ((continuous_eval_const _).comp ((Emb1.continuous_map _ _).comp continuous_subtype_val)))

/-- The embedding of `k` cubes in `l` cubes given by target cubes and rectilinear maps whose
images are disjoint. -/
def ofRectData (c' : Fin k → Fin l) (ρ : Fin k → RectMap n)
    (h : Function.Injective (rectMap c' ρ)) : Emb1 (Sum.inl k : Piece n) (Sum.inl l) :=
  ⟨(rectMap c' ρ, rectPath ρ),
    (isRectPair_iff.2 ⟨h, fun c => ⟨c' c, ρ c, fun _ => ⟨rfl, fun _ => rfl⟩⟩⟩ :
      IsRectPair _ _).isEmb1⟩

/-- An embedding given by rectilinear maps is rectilinear. -/
theorem isRect_ofRectData (c' : Fin k → Fin l) (ρ : Fin k → RectMap n)
    (h : Function.Injective (rectMap c' ρ)) : (ofRectData c' ρ h).IsRect :=
  isRectPair_iff.2 ⟨h, fun c => ⟨c' c, ρ c, fun _ => ⟨rfl, fun _ => rfl⟩⟩⟩

/-- The embedding given by rectilinear maps depends continuously on the data. -/
theorem continuous_ofRectData {T : Type*} [TopologicalSpace T] (c' : T → Fin k → Fin l)
    (ρ : T → Fin k → RectMap n) (hc : ∀ c, Continuous fun t => c' t c)
    (hρ : ∀ c, Continuous fun t => ρ t c) (h : ∀ t, Function.Injective (rectMap (c' t) (ρ t))) :
    Continuous fun t => ofRectData (c' t) (ρ t) (h t) := by
  have h1 : Continuous fun q : T × Fin k => ρ q.1 q.2 :=
    continuous_prod_of_discrete_right.2 hρ
  have h0 : Continuous fun q : T × Fin k => c' q.1 q.2 :=
    continuous_prod_of_discrete_right.2 hc
  refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
  · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact (h0.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (RectMap.continuous_apply_uncurry.comp
        ((h1.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
          (continuous_snd.comp continuous_snd)))
  · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact RectMap.continuous_twist.comp
      ((h1.comp (continuous_fst.prodMk
        (continuous_fst.comp (continuous_fst.comp continuous_snd)))).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))

/-! ### Slots -/

/-- A slot with the index `j` is an embedding in the member `j`. -/
theorem exists_slot_eq {X : FrFam.{w} d} {P : Piece d} (s : FrFam.Slot P X) {j : Fin X.card}
    (h : s.index = some j) : ∃ e, s = Sum.inr ⟨j, e⟩ := by
  rcases s with u | ⟨j', e⟩
  · exact absurd h (by simp [FrFam.Slot.index])
  · obtain rfl : j' = j := Option.some_inj.1 h
    exact ⟨e, rfl⟩

/-- The embedding of a slot in the member with its index. -/
def slotEmb {X : FrFam.{w} d} {P : Piece d} (s : FrFam.Slot P X) {j : Fin X.card}
    (h : s.index = some j) : Emb1 P (X.piece j) :=
  (exists_slot_eq s h).choose

/-- A slot is its embedding in the member with its index. -/
theorem eq_slotEmb {X : FrFam.{w} d} {P : Piece d} (s : FrFam.Slot P X) {j : Fin X.card}
    (h : s.index = some j) : s = Sum.inr ⟨j, slotEmb s h⟩ :=
  (exists_slot_eq s h).choose_spec

/-- The embedding of a slot given as an embedding is that embedding. -/
theorem slotEmb_eq {X : FrFam.{w} d} {P : Piece d} {s : FrFam.Slot P X} {j : Fin X.card}
    (h : s.index = some j) {e : Emb1 P (X.piece j)} (hs : s = Sum.inr ⟨j, e⟩) :
    slotEmb s h = e :=
  eq_of_heq (Sigma.mk.inj (Sum.inr.inj ((eq_slotEmb s h).symm.trans hs))).2

/-- The embedding of a rectilinear slot is rectilinear. -/
theorem isRect_slotEmb {X : FrFam.{w} d} {P : Piece d} {s : FrFam.Slot P X} (hs : s.IsRect)
    {j : Fin X.card} (h : s.index = some j) : (slotEmb s h).IsRect := by
  rw [eq_slotEmb s h] at hs
  exact hs

end ChainFactorization
