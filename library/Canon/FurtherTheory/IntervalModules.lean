import Canon.ChainFactorization.HigherCentre
import Canon.ChainFactorization.CubeProduct
import Canon.Lemmas.FactorizationHomology.RectilinearFamilies

/-!
# Little intervals as algebras

A rectilinear morphism between families of unions of intervals puts the intervals that go to one
interval in an order, that of their images from left to right.  This is the comparison of the
little intervals with the associative operad, read on families, and followed by the inclusion of
the latter in the operad of left modules at the colour `𝔞`.

## Main definitions

* `FurtherTheory.LittleIntervals.pointImage F x`: the image of a point of an interval of a family.
* `FurtherTheory.LittleIntervals.intervalModulesFunctor`: the comparison of morphisms of unions of
  intervals with operations of families of colours `𝔞`.
* `FurtherTheory.intervalModules`: the map from the families of unions of intervals to the
  envelope of the operad of left modules.
-/

universe w

open CategoryTheory FactorizationHomology InfinityCat Topology ChainFactorization Opposite
open MonoidalCategory

noncomputable section

namespace FurtherTheory

namespace LittleIntervals

/-! ### Images of points -/

/-- The cubes of a family. -/
abbrev Cubes {n : ℕ} (X : FrFam.{w} n) : Type :=
  Σ i : Fin X.card, Fin (cubeCount (X.piece i))

/-- The image of a point of a cube under an embedding of pieces, if it is in a cube. -/
def pieceImage : ∀ {P Q : Piece 1}, Emb1 P Q → Fin (cubeCount P) × Cube 1 →
    Option (Fin (cubeCount Q) × Cube 1)
  | Sum.inl _, Sum.inl _, e, x => some (e.map x)
  | Sum.inl _, Sum.inr _, _, _ => none
  | Sum.inr _, _, _, x => x.1.elim0

/-- The image of a point of a cube under a slot. -/
def slotImage {P : Piece 1} {Y : FrFam.{w} 1} (s : FrFam.Slot P Y)
    (x : Fin (cubeCount P) × Cube 1) : Option (Cubes Y × Cube 1) :=
  Sum.elim (fun _ => none)
    (fun t => (pieceImage t.2 x).map fun r => (⟨t.1, r.1⟩, r.2)) s

variable {X Y Z : FrFam.{w} 1}

/-- The image of a point of an interval of a family under a morphism of families, where it is
not sent to the base point. -/
def pointImage (F : X ⟶ Y) (x : Cubes X × Cube 1) : Option (Cubes Y × Cube 1) :=
  slotImage (F.1 x.1.1) (x.1.2, x.2)

/-- The image under a composite of embeddings. -/
theorem pieceImage_comp {P Q R : Piece 1} (e : Emb1 P Q) (e' : Emb1 Q R) (he : e.IsRect)
    (x : Fin (cubeCount P) × Cube 1) :
    pieceImage (e'.comp e) x = (pieceImage e x).bind (pieceImage e') := by
  match P, Q, R, e, e', he, x with
  | Sum.inr _, _, _, _, _, he, _ => exact he.elim
  | Sum.inl _, Sum.inr _, _, _, _, he, _ => exact he.elim
  | Sum.inl _, Sum.inl _, Sum.inl _, _, _, _, _ => rfl
  | Sum.inl _, Sum.inl _, Sum.inr _, _, _, _, _ => rfl

/-- The image under a composite. -/
theorem pointImage_comp (F : X ⟶ Y) (G : Y ⟶ Z) (hF : FrFam.Hom.IsRectilinear F)
    (x : Cubes X × Cube 1) :
    pointImage (F ≫ G) x = (pointImage F x).bind (pointImage G) := by
  obtain ⟨⟨i, c⟩, y⟩ := x
  have he := hF i
  change slotImage ((F ≫ G).1 i) (c, y) = (slotImage (F.1 i) (c, y)).bind (pointImage G)
  rw [FrFam.comp_val]
  rcases hi : F.1 i with u | ⟨j, e⟩
  · rw [FrFam.Slot.comp_inl]
    rfl
  · rw [hi] at he
    rcases hj : G.1 j with u | ⟨m, e'⟩
    · rw [FrFam.Slot.comp_inr_inl G.1 j e hj]
      change none = ((pieceImage e (c, y)).map _).bind (pointImage G)
      rcases pieceImage e (c, y) with _ | r
      · rfl
      · change none = slotImage (G.1 j) r
        rw [hj]
        rfl
    · rw [FrFam.Slot.comp_inr_inr G.1 j e hj]
      change (pieceImage (e'.comp e) (c, y)).map _ =
        ((pieceImage e (c, y)).map _).bind (pointImage G)
      rw [pieceImage_comp e e' he]
      rcases pieceImage e (c, y) with _ | r
      · rfl
      · change (pieceImage e' r).map _ = slotImage (G.1 j) r
        rw [hj]
        rfl

/-- The identity fixes the points. -/
theorem pointImage_id (hX : FrFam.Hom.IsRectilinear (𝟙 X)) (x : Cubes X × Cube 1) :
    pointImage (𝟙 X) x = some x := by
  obtain ⟨⟨i, c⟩, y⟩ := x
  have hi : (Emb1.id (X.piece i)).IsRect := hX i
  have key : ∀ {P : Piece 1}, (Emb1.id P).IsRect → ∀ z : Fin (cubeCount P) × Cube 1,
      pieceImage (Emb1.id P) z = some z := by
    intro P h z
    rcases P with k | M
    · rfl
    · exact h.elim
  change (pieceImage (Emb1.id (X.piece i)) (c, y)).map _ = _
  rw [key hi]
  rfl

/-- The member of the image is the index of the member. -/
theorem map_pointImage {F : X ⟶ Y} (hF : FrFam.Hom.IsRectilinear F) (x : Cubes X × Cube 1) :
    (pointImage F x).map (fun u => u.1.1) = (F.1 x.1.1).index := by
  obtain ⟨⟨i, c⟩, y⟩ := x
  have he := hF i
  change Option.map _ (slotImage (F.1 i) (c, y)) = (F.1 i).index
  rcases hi : F.1 i with u | ⟨j, e⟩
  · rfl
  · rw [hi] at he
    have key : ∀ {P Q : Piece 1} (e : Emb1 P Q), e.IsRect → ∀ z,
        ∃ r, pieceImage e z = some r := by
      intro P Q e h z
      match P, Q, e, h, z with
      | Sum.inr _, _, _, h, _ => exact h.elim
      | Sum.inl _, Sum.inr _, _, h, _ => exact h.elim
      | Sum.inl _, Sum.inl _, e, _, z => exact ⟨e.map z, rfl⟩
    obtain ⟨r, hr⟩ := key e he (c, y)
    change Option.map _ ((pieceImage e (c, y)).map _) = some j
    rw [hr]
    rfl

/-- On each interval a rectilinear morphism is an affine map into one interval. -/
theorem exists_rect_pointImage {F : X ⟶ Y} (hF : FrFam.Hom.IsRectilinear F) {p : Cubes X}
    {y₀ : Cube 1} {u : Cubes Y × Cube 1} (h : pointImage F (p, y₀) = some u) :
    ∃ σ : RectMap 1, ∀ y, pointImage F (p, y) = some (u.1, σ.apply y) := by
  obtain ⟨i, c⟩ := p
  have he := hF i
  change slotImage (F.1 i) (c, y₀) = some u at h
  rcases hi : F.1 i with v | ⟨j, e⟩
  · rw [hi] at h
    exact (Option.some_ne_none u h.symm).elim
  · rw [hi] at he h
    have key : ∀ {P Q : Piece 1} (e : Emb1 P Q), e.IsRect → ∀ c : Fin (cubeCount P),
        ∃ c' σ, ∀ y, pieceImage e (c, y) = some (c', RectMap.apply σ y) := by
      intro P Q e h c
      match P, Q, e, h, c with
      | Sum.inr _, _, _, h, _ => exact h.elim
      | Sum.inl _, Sum.inr _, _, h, _ => exact h.elim
      | Sum.inl _, Sum.inl _, e, h, c =>
        exact ⟨_, _, fun y => congrArg some (map_eq_rectPart e h c y)⟩
    obtain ⟨c', σ, hσ⟩ := key e he c
    change (pieceImage e (c, y₀)).map _ = some u at h
    rw [hσ] at h
    refine ⟨σ, fun y => ?_⟩
    change slotImage (F.1 i) (c, y) = _
    rw [hi]
    change (pieceImage e (c, y)).map _ = _
    rw [hσ, ← Option.some.inj h]
    rfl

/-- A morphism of families is injective on the points that it does not send to the base
point. -/
theorem pointImage_injective {F : X ⟶ Y} {x x' : Cubes X × Cube 1} {u : Cubes Y × Cube 1}
    (h : pointImage F x = some u) (h' : pointImage F x' = some u) : x = x' := by
  obtain ⟨⟨i, c⟩, y⟩ := x
  obtain ⟨⟨i', c'⟩, y'⟩ := x'
  change slotImage (F.1 i) (c, y) = some u at h
  change slotImage (F.1 i') (c', y') = some u at h'
  rcases hi : F.1 i with v | ⟨j, e⟩
  · rw [hi] at h
    exact (Option.some_ne_none u h.symm).elim
  rcases hi' : F.1 i' with v | ⟨j', e'⟩
  · rw [hi'] at h'
    exact (Option.some_ne_none u h'.symm).elim
  rw [hi] at h
  rw [hi'] at h'
  obtain ⟨r, hr, hru⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨r', hr', hru'⟩ := Option.map_eq_some_iff.1 h'
  have hu := hru.trans hru'.symm
  obtain ⟨hjc, hy⟩ := Prod.mk.inj hu
  obtain ⟨hj, hc⟩ := Sigma.mk.inj hjc
  subst hj
  have hrr : r = r' := Prod.ext (eq_of_heq hc) hy
  subst hrr
  have key : ∀ {P P' Q : Piece 1} (e : Emb1 P Q) (e' : Emb1 P' Q) {z : Fin (cubeCount P) × Cube 1}
      {z' : Fin (cubeCount P') × Cube 1} {r}, pieceImage e z = some r →
        pieceImage e' z' = some r → ¬ Disjoint (Set.range e.map) (Set.range e'.map) := by
    intro P P' Q e e' z z' r hz hz'
    match P, P', Q, e, e', z, z', r, hz, hz' with
    | Sum.inr _, _, _, _, _, z, _, _, _, _ => exact z.1.elim0
    | Sum.inl _, Sum.inr _, _, _, _, _, z', _, _, _ => exact z'.1.elim0
    | Sum.inl _, Sum.inl _, Sum.inr _, _, _, _, _, _, hz, _ =>
      exact (Option.some_ne_none _ hz.symm).elim
    | Sum.inl _, Sum.inl _, Sum.inl _, e, e', z, z', r, hz, hz' =>
      exact fun hd => Set.disjoint_left.1 hd ⟨z, rfl⟩
        ⟨z', (Option.some.inj hz').trans (Option.some.inj hz).symm⟩
  have key' : ∀ {P Q : Piece 1} (e : Emb1 P Q) {z z' : Fin (cubeCount P) × Cube 1}
      {r}, pieceImage e z = some r → pieceImage e z' = some r → z = z' := by
    intro P Q e z z' r hz hz'
    match P, Q, e, z, z', r, hz, hz' with
    | Sum.inr _, _, _, z, _, _, _, _ => exact z.1.elim0
    | Sum.inl _, Sum.inr _, _, _, _, _, hz, _ => exact (Option.some_ne_none _ hz.symm).elim
    | Sum.inl _, Sum.inl _, e, z, z', r, hz, hz' =>
      exact e.injective_map ((Option.some.inj hz).trans (Option.some.inj hz').symm)
  by_cases hii : i = i'
  · subst hii
    obtain rfl : e = e' :=
      eq_of_heq (Sigma.mk.inj (Sum.inr.inj (hi.symm.trans hi'))).2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (key' e hr hr')
    rfl
  · exact absurd (F.2 i i' j e e' hii hi hi') (key e e' hr hr')

/-! ### The order of the images -/

/-- The middle of an interval. -/
def middle : Cube 1 := Cube.const 0 (by norm_num)

/-- Two rectilinear maps of the interval with disjoint images are ordered as the middles of
their images are. -/
theorem apply_lt_apply (σ ρ : RectMap 1) (hd : ∀ y y', σ.apply y ≠ ρ.apply y')
    (h : σ.shift 0 < ρ.shift 0) (y y' : Cube 1) :
    (σ.apply y).1 0 < (ρ.apply y').1 0 := by
  by_contra hle
  push Not at hle
  change ρ.scale 0 * y'.1 0 + ρ.shift 0 ≤ σ.scale 0 * y.1 0 + σ.shift 0 at hle
  set a := σ.shift 0 - ρ.shift 0 with ha
  set b := σ.scale 0 * y.1 0 - ρ.scale 0 * y'.1 0 with hb
  have hb0 : 0 < b := by linarith
  set s := -a / b with hs
  have hs0 : 0 ≤ s := div_nonneg (by linarith) hb0.le
  have hs1 : s ≤ 1 := (div_le_one hb0).2 (by linarith)
  have hmem : ∀ z : Cube 1, (fun i => s * z.1 i) ∈ Cube 1 := fun z i => by
    change |s * z.1 i| < 1
    rw [abs_mul, abs_of_nonneg hs0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs1).trans_lt (z.2 i)
  refine hd ⟨_, hmem y⟩ ⟨_, hmem y'⟩ (Subtype.ext (funext fun i => ?_))
  obtain rfl : i = 0 := Subsingleton.elim _ _
  change σ.scale 0 * (s * y.1 0) + σ.shift 0 = ρ.scale 0 * (s * y'.1 0) + ρ.shift 0
  have hsb : s * b = -a := div_mul_cancel₀ _ hb0.ne'
  rw [hb] at hsb
  linarith

/-- The middle of the image of an interval under a rectilinear map is its shift. -/
theorem apply_middle (σ : RectMap 1) : (σ.apply middle).1 0 = σ.shift 0 := by
  change σ.scale 0 * (0 : ℝ) + σ.shift 0 = σ.shift 0
  rw [mul_zero, zero_add]

/-- In one interval, a rectilinear morphism keeps the order of points; between two intervals
with one target it is that of the images of their middles. -/
theorem pointImage_lt {F : X ⟶ Y} (hF : FrFam.Hom.IsRectilinear F) {p p' : Cubes X}
    {y y' : Cube 1} {r : Cubes Y} {z z' w w' : Cube 1}
    (h : pointImage F (p, y) = some (r, z)) (h' : pointImage F (p', y') = some (r, z'))
    (hw : pointImage F (p, middle) = some (r, w)) (hw' : pointImage F (p', middle) = some (r, w'))
    (hlt : (p = p' ∧ y.1 0 < y'.1 0) ∨ (p ≠ p' ∧ w.1 0 < w'.1 0)) :
    z.1 0 < z'.1 0 := by
  obtain ⟨σ, hσ⟩ := exists_rect_pointImage hF h
  obtain ⟨ρ, hρ⟩ := exists_rect_pointImage hF h'
  have e₁ : z = σ.apply y := congrArg Prod.snd (Option.some.inj (h.symm.trans (hσ y)))
  have e₂ : z' = ρ.apply y' := congrArg Prod.snd (Option.some.inj (h'.symm.trans (hρ y')))
  have e₃ : w = σ.apply middle := congrArg Prod.snd (Option.some.inj (hw.symm.trans (hσ _)))
  have e₄ : w' = ρ.apply middle := congrArg Prod.snd (Option.some.inj (hw'.symm.trans (hρ _)))
  subst e₁ e₂ e₃ e₄
  rcases hlt with ⟨rfl, hy⟩ | ⟨hp, hm⟩
  · have e : ρ.apply y' = σ.apply y' :=
      congrArg Prod.snd (Option.some.inj ((hρ y').symm.trans (hσ y')))
    rw [e]
    change σ.scale 0 * y.1 0 + σ.shift 0 < σ.scale 0 * y'.1 0 + σ.shift 0
    linarith [mul_lt_mul_of_pos_left hy (σ.scale_pos 0)]
  · rw [apply_middle, apply_middle] at hm
    exact apply_lt_apply σ ρ (fun t t' he => hp (congrArg Prod.fst
      (pointImage_injective (hσ t) ((hρ t').trans (congrArg (fun v => some (r, v)) he.symm))))) hm
      y y'

/-! ### Unions of intervals as families of colours -/

/-- The intervals of a family of unions of intervals as colours `𝔞`, numbered member by
member. -/
def modulesOf (X : RectFam.{w} 1) : ModuleFamily.{w} :=
  ⟨X.1.card, leftModuleOperad.Pair.mk (∑ i, cubeCount (X.1.piece i)) ∅,
    fun a => (finSigmaFinEquiv.symm a).1⟩

variable {A B C : RectFam.{w} 1}

/-- The image of the middle of the interval with the given number. -/
def middleImage (F : A ⟶ B) (a : Fin (modulesOf A).points.1) : Option (Cubes B.1 × Cube 1) :=
  pointImage F.1 (finSigmaFinEquiv.symm a, middle)

/-- The number of the interval into which an interval goes. -/
def target (F : A ⟶ B) (a : Fin (modulesOf A).points.1) : Option (Fin (modulesOf B).points.1) :=
  (middleImage F a).map fun u => finSigmaFinEquiv u.1

/-- The position of the middle of the image of an interval. -/
def position (F : A ⟶ B) (a : Fin (modulesOf A).points.1) : ℝ :=
  (middleImage F a).elim 0 fun u => u.2.1 0

/-- The intervals that go into a given one, from left to right. -/
def fibre (F : A ⟶ B) (b : Fin (modulesOf B).points.1) : List (Fin (modulesOf A).points.1) :=
  ((List.finRange (modulesOf A).points.1).filter fun a => decide (target F a = some b)).mergeSort
    fun a a' => decide (position F a ≤ position F a')

/-- The intervals of a fibre are those that go to the given one. -/
theorem mem_fibre (F : A ⟶ B) (a : Fin (modulesOf A).points.1)
    (b : Fin (modulesOf B).points.1) : a ∈ fibre F b ↔ target F a = some b := by
  simp [fibre]

/-- A fibre has no repetition. -/
theorem nodup_fibre (F : A ⟶ B) (b : Fin (modulesOf B).points.1) : (fibre F b).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.2 ((List.nodup_finRange _).filter _)

/-- The middle image of an interval with target `b` is in `b` at its position. -/
theorem middleImage_eq {F : A ⟶ B} {a : Fin (modulesOf A).points.1}
    {b : Fin (modulesOf B).points.1} (h : target F a = some b) :
    ∃ z : Cube 1, middleImage F a = some (finSigmaFinEquiv.symm b, z) ∧
      position F a = z.1 0 := by
  obtain ⟨⟨r, z⟩, hu, rfl⟩ := Option.map_eq_some_iff.1 h
  refine ⟨z, hu.trans (congrArg (fun v => some (v, z)) (Equiv.symm_apply_apply _ r).symm), ?_⟩
  rw [position, hu]
  rfl

/-- Different intervals with one target have different positions. -/
theorem position_injective {F : A ⟶ B} {a a' : Fin (modulesOf A).points.1}
    {b : Fin (modulesOf B).points.1} (h : target F a = some b) (h' : target F a' = some b)
    (he : position F a = position F a') : a = a' := by
  obtain ⟨z, hz, hp⟩ := middleImage_eq h
  obtain ⟨z', hz', hp'⟩ := middleImage_eq h'
  have e : z = z' := Subtype.ext (funext fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact hp.symm.trans (he.trans hp'))
  subst e
  exact finSigmaFinEquiv.symm.injective (congrArg Prod.fst (pointImage_injective hz hz'))

/-- A fibre is ordered from left to right. -/
theorem pairwise_fibre (F : A ⟶ B) (b : Fin (modulesOf B).points.1) :
    (fibre F b).Pairwise fun a a' => position F a < position F a' := by
  have h : (fibre F b).Pairwise fun a a' => decide (position F a ≤ position F a') = true :=
    List.pairwise_mergeSort (fun x y z h h' => decide_eq_true
      ((of_decide_eq_true h).trans (of_decide_eq_true h')))
      (fun x y => by simp [le_total]) _
  exact (h.and (nodup_fibre F b)).imp_of_mem fun ha ha' hh => lt_of_le_of_ne
    (of_decide_eq_true hh.1) fun he =>
      hh.2 (position_injective ((mem_fibre F _ b).1 ha) ((mem_fibre F _ b).1 ha') he)

/-- A list with the members and the order of a fibre is that fibre. -/
theorem fibre_eq (F : A ⟶ B) (b : Fin (modulesOf B).points.1)
    {l : List (Fin (modulesOf A).points.1)}
    (hl : l.Pairwise fun a a' => position F a < position F a')
    (hm : ∀ a, a ∈ l ↔ target F a = some b) : fibre F b = l := by
  have hp : (fibre F b).Perm l :=
    (List.perm_ext_iff_of_nodup (nodup_fibre F b) (hl.imp fun h => ne_of_apply_ne _ h.ne)).2
      fun a => (mem_fibre F a b).trans (hm a).symm
  exact hp.eq_of_pairwise (fun _ _ _ _ h h' => absurd h (lt_asymm h')) (pairwise_fibre F b) hl

/-- The member of a target is the index of the member. -/
theorem index_target (F : A ⟶ B) (a : Fin (modulesOf A).points.1) :
    (FrFam.indexFunctor 1).map F.1 ((modulesOf A).index a) =
      (target F a).map (modulesOf B).index := by
  refine (map_pointImage F.2 (finSigmaFinEquiv.symm a, middle)).symm.trans ?_
  refine Eq.trans ?_ (Option.map_map (modulesOf B).index (fun u => finSigmaFinEquiv u.1)
    (middleImage F a)).symm
  exact congrArg (fun φ => Option.map φ (middleImage F a))
    (funext fun u => (congrArg Sigma.fst (Equiv.symm_apply_apply _ u.1)).symm)

/-- The operation of a morphism: the intervals with one target are multiplied from left to
right. -/
def operation (F : A ⟶ B) : modulesOf A ⟶ modulesOf B :=
  ⟨(⟨(target F, fibre F), nodup_fibre F, mem_fibre F, fun _ h => h.elim, fun _ h => h.elim⟩,
    (FrFam.indexFunctor 1).map F.1), index_target F⟩

/-- An interval goes to where the middle of its image goes. -/
theorem target_comp (F : A ⟶ B) (G : B ⟶ C) (a : Fin (modulesOf A).points.1) :
    target (F ≫ G) a = (target F a).bind (target G) := by
  change (pointImage (F.1 ≫ G.1) _).map _ = _
  rw [pointImage_comp F.1 G.1 F.2]
  rcases h : middleImage F a with _ | u
  · rw [target, h]
    change Option.map _ ((middleImage F a).bind _) = _
    rw [h]
    rfl
  · rw [target, h]
    change Option.map _ ((middleImage F a).bind _) = target G (finSigmaFinEquiv u.1)
    rw [h]
    change (pointImage G.1 u).map _ = (pointImage G.1 _).map _
    rw [Equiv.symm_apply_apply]
    rcases h' : pointImage G.1 (u.1, middle) with _ | v
    · rcases h'' : pointImage G.1 u with _ | v'
      · rfl
      · obtain ⟨σ, hσ⟩ := exists_rect_pointImage G.2 h''
        exact absurd ((hσ middle).symm.trans h') (Option.some_ne_none _)
    · obtain ⟨σ, hσ⟩ := exists_rect_pointImage G.2 h'
      rw [hσ u.2]
      rfl

/-- The position under a composite of intervals in one target, compared. -/
theorem position_comp_lt (F : A ⟶ B) (G : B ⟶ C) {a a' : Fin (modulesOf A).points.1}
    {b b' : Fin (modulesOf B).points.1} {c : Fin (modulesOf C).points.1}
    (ha : target F a = some b) (ha' : target F a' = some b') (hb : target G b = some c)
    (hb' : target G b' = some c)
    (h : (b = b' ∧ position F a < position F a') ∨ (b ≠ b' ∧ position G b < position G b')) :
    position (F ≫ G) a < position (F ≫ G) a' := by
  obtain ⟨y, hy, hpy⟩ := middleImage_eq ha
  obtain ⟨y', hy', hpy'⟩ := middleImage_eq ha'
  obtain ⟨w, hw, hpw⟩ := middleImage_eq hb
  obtain ⟨w', hw', hpw'⟩ := middleImage_eq hb'
  obtain ⟨z, hz, hpz⟩ := middleImage_eq
    (show target (F ≫ G) a = some c by rw [target_comp, ha]; exact hb)
  obtain ⟨z', hz', hpz'⟩ := middleImage_eq
    (show target (F ≫ G) a' = some c by rw [target_comp, ha']; exact hb')
  have hzy : pointImage G.1 (finSigmaFinEquiv.symm b, y) = some (finSigmaFinEquiv.symm c, z) :=
    ((congrArg (fun o => Option.bind o (pointImage G.1)) hy).symm.trans
      (pointImage_comp F.1 G.1 F.2 _).symm).trans hz
  have hzy' : pointImage G.1 (finSigmaFinEquiv.symm b', y') = some (finSigmaFinEquiv.symm c, z') :=
    ((congrArg (fun o => Option.bind o (pointImage G.1)) hy').symm.trans
      (pointImage_comp F.1 G.1 F.2 _).symm).trans hz'
  rw [hpz, hpz']
  refine pointImage_lt G.2 hzy hzy' hw hw' ?_
  rw [← hpy, ← hpy', ← hpw, ← hpw']
  exact h.imp (fun h => ⟨congrArg _ h.1, h.2⟩)
    fun h => ⟨fun e => h.1 (finSigmaFinEquiv.symm.injective e), h.2⟩

/-- The operation of the identity is the identity. -/
theorem operation_id (A : RectFam.{w} 1) : operation (𝟙 A) = 𝟙 (modulesOf A) := by
  have ht : ∀ a, target (𝟙 A) a = some a := fun a => by
    change (pointImage (𝟙 A.1) _).map _ = _
    rw [pointImage_id A.2]
    exact congrArg some (finSigmaFinEquiv.apply_symm_apply a)
  exact Subtype.ext (Prod.ext (leftModuleOperad.Pair.Hom.ext (funext ht)
    (funext fun b => fibre_eq _ b (List.pairwise_singleton _ _) fun a =>
      List.mem_singleton.trans (Option.some_inj.symm.trans (Iff.of_eq (by rw [ht])))))
    ((FrFam.indexFunctor 1).map_id A.1))

/-- The operation of a composite is the composite of the operations. -/
theorem operation_comp (F : A ⟶ B) (G : B ⟶ C) :
    operation (F ≫ G) = operation F ≫ operation G := by
  refine Subtype.ext (Prod.ext (leftModuleOperad.Pair.Hom.ext (funext (target_comp F G))
    (funext fun c => fibre_eq _ c ?_ fun a => ?_)) ((FrFam.indexFunctor 1).map_comp F.1 G.1))
  · refine List.pairwise_flatMap.2 ⟨fun b hb => (pairwise_fibre F b).imp_of_mem
      fun ha ha' h => position_comp_lt F G ((mem_fibre F _ b).1 ha) ((mem_fibre F _ b).1 ha')
        ((mem_fibre G b c).1 hb) ((mem_fibre G b c).1 hb) (Or.inl ⟨rfl, h⟩),
      ((pairwise_fibre G c).and (nodup_fibre G c)).imp_of_mem fun hb hb' h x hx y hy =>
        position_comp_lt F G ((mem_fibre F x _).1 hx) ((mem_fibre F y _).1 hy)
          ((mem_fibre G _ c).1 hb) ((mem_fibre G _ c).1 hb') (Or.inr ⟨h.2, h.1⟩)⟩
  · change a ∈ (fibre G c).flatMap (fibre F) ↔ _
    rw [target_comp, Option.bind_eq_some_iff, List.mem_flatMap]
    exact ⟨fun ⟨b, hb, ha⟩ => ⟨b, (mem_fibre F a b).1 ha, (mem_fibre G b c).1 hb⟩,
      fun ⟨b, ha, hb⟩ => ⟨b, (mem_fibre G b c).2 hb, (mem_fibre F a b).2 ha⟩⟩

/-- Families of unions of intervals as families of colours `𝔞`, functorially. -/
def orderingFunctor : RectFam.{w} 1 ⥤ ModuleFamily.{w} where
  obj := modulesOf
  map := operation
  map_id := operation_id
  map_comp := operation_comp

/-! ### Constancy on paths -/

/-- The image of a point, with the base point added, depends continuously on the morphism. -/
theorem continuous_pointImage (x : Cubes X × Cube 1) :
    Continuous fun F : X ⟶ Y =>
      (pointImage F x).elim (Sum.inl PUnit.unit : PUnit.{1} ⊕ (Cubes Y × Cube 1)) Sum.inr := by
  obtain ⟨⟨i, c⟩, y⟩ := x
  have hs : Continuous fun s : FrFam.Slot (X.piece i) Y =>
      (slotImage s (c, y)).elim (Sum.inl PUnit.unit : PUnit.{1} ⊕ (Cubes Y × Cube 1)) Sum.inr := by
    refine continuous_sum_dom.2 ⟨continuous_const, continuous_sigma fun j => ?_⟩
    have key : ∀ {P Q : Piece 1} (z : Fin (cubeCount P) × Cube 1)
        (f : Fin (cubeCount Q) → Cubes Y),
        Continuous fun e : Emb1 P Q => ((pieceImage e z).map fun r => (f r.1, r.2)).elim
          (Sum.inl PUnit.unit : PUnit.{1} ⊕ (Cubes Y × Cube 1)) Sum.inr := by
      intro P Q z f
      match P, Q, z, f with
      | Sum.inr _, _, z, _ => exact z.1.elim0
      | Sum.inl _, Sum.inr _, _, _ => exact continuous_const
      | Sum.inl a, Sum.inl b, z, f =>
        have he := (continuous_eval_const (F := C(Fin a × Cube 1, Fin b × Cube 1)) z).comp
          (Emb1.continuous_map (n := 1) (Sum.inl a) (Sum.inl b))
        exact continuous_inr.comp
          ((continuous_of_discreteTopology.comp (continuous_fst.comp he)).prodMk
            (continuous_snd.comp he))
    exact key (c, y) fun r => ⟨j, r⟩
  exact hs.comp ((continuous_apply i).comp continuous_subtype_val)

variable {T : Type} [TopologicalSpace T]

/-- The target of an interval is locally constant in the morphism. -/
theorem isLocallyConstant_target (γ : C(T, A ⟶ B)) (a : Fin (modulesOf A).points.1) :
    IsLocallyConstant fun t => target (γ t) a := by
  have hc : Continuous fun t => Sum.map id Prod.fst
      ((middleImage (γ t) a).elim (Sum.inl PUnit.unit : PUnit.{1} ⊕ (Cubes B.1 × Cube 1))
        Sum.inr) :=
    (continuous_id.sumMap continuous_fst).comp
      ((continuous_pointImage _).comp (continuous_subtype_val.comp γ.continuous))
  have h := ((IsLocallyConstant.iff_continuous _).2 hc).comp
    (Sum.elim (fun _ => none) fun r => some (finSigmaFinEquiv r))
  intro s
  rw [show (fun t => target (γ t) a) = (Sum.elim (fun _ => none) fun r =>
      some (finSigmaFinEquiv r)) ∘ fun t => Sum.map id Prod.fst
        ((middleImage (γ t) a).elim (Sum.inl PUnit.unit : PUnit.{1} ⊕ (Cubes B.1 × Cube 1))
          Sum.inr) from funext fun t => by
    change (middleImage (γ t) a).map _ = Sum.elim _ _ (Sum.map _ _ _)
    rcases middleImage (γ t) a <;> rfl]
  exact h s

/-- The position of an interval depends continuously on the morphism. -/
theorem continuous_position (γ : C(T, A ⟶ B)) (a : Fin (modulesOf A).points.1) :
    Continuous fun t => position (γ t) a := by
  refine ((Continuous.sumElim (continuous_const (y := (0 : ℝ)))
    ((continuous_apply 0).comp (continuous_subtype_val.comp continuous_snd))).comp
      ((continuous_pointImage (finSigmaFinEquiv.symm a, middle)).comp
        (continuous_subtype_val.comp γ.continuous))).congr fun t => ?_
  change Sum.elim _ _ ((middleImage (γ t) a).elim _ _) = (middleImage (γ t) a).elim _ _
  rcases middleImage (γ t) a <;> rfl

/-- The operation is locally constant in the morphism. -/
theorem isLocallyConstant_operation (γ : C(T, A ⟶ B)) :
    IsLocallyConstant fun t => operation (γ t) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun t₀ => ?_
  have ht : ∀ a, ∀ᶠ t in nhds t₀, target (γ t) a = target (γ t₀) a := fun a =>
    (IsLocallyConstant.iff_eventually_eq _).1 (isLocallyConstant_target γ a) t₀
  have hlt : ∀ a a', ∀ᶠ t in nhds t₀,
      position (γ t₀) a < position (γ t₀) a' → position (γ t) a < position (γ t) a' := by
    intro a a'
    by_cases hh : position (γ t₀) a < position (γ t₀) a'
    · exact ((isOpen_lt (continuous_position γ a) (continuous_position γ a')).eventually_mem
        hh).mono fun _ ht _ => ht
    · exact Filter.Eventually.of_forall fun _ h => absurd h hh
  have hi : ∀ᶠ t in nhds t₀, (FrFam.indexFunctor 1).map (γ t).1 =
      (FrFam.indexFunctor 1).map (γ t₀).1 :=
    (IsLocallyConstant.iff_eventually_eq _).1
      ((FrFam.isLocallyConstant_hom_index A.1 B.1).comp_continuous
        (continuous_subtype_val.comp γ.continuous)) t₀
  filter_upwards [Filter.eventually_all.2 ht,
    Filter.eventually_all.2 fun a => Filter.eventually_all.2 (hlt a), hi] with t h₁ h₂ h₃
  exact Subtype.ext (Prod.ext (leftModuleOperad.Pair.Hom.ext (funext h₁) (funext fun b =>
    fibre_eq _ b ((pairwise_fibre (γ t₀) b).imp fun h => h₂ _ _ h) fun a => by
      rw [h₁ a]; exact mem_fibre (γ t₀) a b)) h₃)

/-- The functor is locally constant on each space of morphisms. -/
theorem isLocallyConstant_orderingFunctor (A B : RectFam.{w} 1) :
    IsLocallyConstant fun F : A ⟶ B => orderingFunctor.map F :=
  isLocallyConstant_operation (ContinuousMap.id (A ⟶ B))

/-- The comparison of rectilinear morphisms of unions of intervals with the associative operad at
the colour `𝔞`: a family goes to one colour `𝔞` for each of its intervals, and a morphism to the
map of the intervals in which those with one target are multiplied in the order, from left to
right, of their images.  It is locally constant in the morphism, so it is a functor of
topological categories to a discrete one.

See more: lurie-ha p.759
Convention: the functor of topological categories of Example 5.1.0.7, on envelopes: unions of intervals for single ones, numbered member by member, and landing at the colour 𝔞 of the left module operad. -/
def intervalModulesFunctor : {G : RectFam.{w} 1 ⥤ ModuleFamily.{w} //
    ∀ A B : RectFam.{w} 1, IsLocallyConstant fun F : A ⟶ B => G.map F} :=
  ⟨orderingFunctor, isLocallyConstant_orderingFunctor⟩

/-- The operations are constant on edges of the spaces of morphisms. -/
theorem isConstantOnEdges_intervalModulesFunctor :
    CoherentNerve.IsConstantOnEdges intervalModulesFunctor.{w}.1 := by
  intro A B e
  rw [RectFam.homEquiv'_symm_eq, RectFam.homEquiv'_symm_eq]
  have : PreconnectedSpace (stdSimplex ℝ (Fin 2)) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ (Fin 2)).isPreconnected
  exact ((intervalModulesFunctor.2 A B).comp_continuous
    (TopCat.toSSetObjEquiv (TopCat.of (A ⟶ B)) (op (SimplexCategory.mk 1)) e).continuous
      ).apply_eq_of_preconnectedSpace _ _

end LittleIntervals

open LittleIntervals

open SSet in
/-- The comparison of the little intervals with the associative operad, followed by the
inclusion of the latter at the colour `𝔞` of the operad of left modules, on symmetric monoidal
envelopes: the map from the families of unions of intervals to the nerve of families of colours
of left modules.  A family goes to the family with the same members and one colour `𝔞` for each
interval of a member; a morphism goes to the map of the intervals with, in each fibre, the
order from left to right of their images.  It is constant along isotopies, so it passes from the
topological category to the homotopy coherent nerve.

See more: lurie-ha p.759
See more: lurie-ha p.506
Convention: the equivalence of Example 5.1.0.7 read on envelopes, unions of intervals for single ones; intervals are numbered member by member; the colour of the algebra is 𝔞. -/
def intervalModules : (cubeFamilies.{w} 1 : SSet.{w}) ⟶ nerve ModuleFamily.{w} :=
  RectFam.nerveIso.inv ≫
    { app := fun Δ => ↾fun S =>
        CoherentNerve.toNerveApp isConstantOnEdges_intervalModulesFunctor Δ.unop.len S
      naturality := fun Δ Δ' g => by
        ext S
        exact CoherentNerve.toNerveApp_naturality isConstantOnEdges_intervalModulesFunctor
          g.unop S }

end FurtherTheory
