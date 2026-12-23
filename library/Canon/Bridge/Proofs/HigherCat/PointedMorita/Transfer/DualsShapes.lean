import Canon.Bridge.Proofs.HigherCat.Duals.CellAdjoints
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Transfer.DualsCurves

/-!
# The curves of an adjunction between an object and its reversal

Four strands over a vertex, alternately up and down, tagged by the four steps of a 4-simplex,
give the simplex of an adjunction between a straight and a reversed curve. Its unit is a cup
between two straight strands, its counits are caps beside them, and each zigzag is a snake beside
a straight strand which is tagged by the base point. A Boolean says in which order the strands
come, so that either kind of strand can be the left adjoint.

## Main definitions

* `HigherCat.Bridge.DualsShapes.strands`, `cupSide`, `capSide`, `zigzag`
-/

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge.DualsShapes

open Canon.Planar (Curve Visit)

/-- The tag sending the one element to `i`, or to the base point. -/
abbrev tag {a : ℕ} (i : Option (Fin a)) :
    Canon.SegalGamma.mk 1 ⟶ toCanonGamma.obj (SegalGamma.ofSimplex.obj (op ⦋a⦌)) :=
  ⟨fun _ => i⟩

/-- Tags are determined by their value. -/
theorem tag_ext {a : ℕ} {φ ψ : Canon.SegalGamma.mk 1 ⟶
    toCanonGamma.obj (SegalGamma.ofSimplex.obj (op ⦋a⦌))} (h : φ.toFun 0 = ψ.toFun 0) : φ = ψ :=
  Canon.SegalGamma.Hom.ext (funext fun i => by rwa [Subsingleton.elim (α := Fin 1) i 0])

variable {a a' : ℕ}

/-- Four strands over a vertex, alternately up and down, the `t`-th tagged `π t`. -/
def strandsOf (π : Fin 4 → Option (Fin a)) : PlaneCurve a ⦋0⦌ :=
  ⟨4, fun t => ⟨0, (t : ℕ) % 2 == 0, tag (π t)⟩⟩

/-- The four strands of a 4-simplex, in the order `o`. -/
def strands (o : Bool) : PlaneCurve 4 ⦋0⦌ :=
  strandsOf fun t => some (bif o then t else t.rev)

/-- Two strands with one tag each, up and then down. -/
def twoStrands (x y : Option (Fin a)) : PlaneCurve a ⦋0⦌ :=
  ⟨2, ![⟨0, true, tag x⟩, ⟨0, false, tag y⟩]⟩

/-- A straight strand beside another one, over an arrow. -/
def straightPair (x y : Option (Fin a)) : PlaneCurve a ⦋1⦌ :=
  ⟨4, ![⟨0, true, tag x⟩, ⟨1, true, tag x⟩, ⟨1, false, tag y⟩, ⟨0, false, tag y⟩]⟩

/-- A cup between two straight strands, the one tagged `str` first exactly when `o` holds. -/
def cupSide (o : Bool) (str cup other : Option (Fin a)) : PlaneCurve a ⦋1⦌ :=
  ⟨6, ![⟨0, true, tag (bif o then str else other)⟩, ⟨1, true, tag (bif o then str else other)⟩,
    ⟨1, false, tag cup⟩, ⟨1, true, tag cup⟩, ⟨1, false, tag (bif o then other else str)⟩,
    ⟨0, false, tag (bif o then other else str)⟩]⟩

/-- A cap beside two straight strands, before them exactly when `o` holds. -/
def capSide (o : Bool) (cap str other : Option (Fin a)) : PlaneCurve a ⦋1⦌ :=
  bif o then
    ⟨6, ![⟨0, true, tag cap⟩, ⟨0, false, tag cap⟩, ⟨0, true, tag str⟩, ⟨1, true, tag str⟩,
      ⟨1, false, tag other⟩, ⟨0, false, tag other⟩]⟩
  else
    ⟨6, ![⟨0, true, tag other⟩, ⟨1, true, tag other⟩, ⟨1, false, tag str⟩, ⟨0, false, tag str⟩,
      ⟨0, true, tag cap⟩, ⟨0, false, tag cap⟩]⟩

/-- A snake beside a straight strand, before it exactly when `o` holds. -/
def zigzag (o : Bool) (snk other : Option (Fin a)) : PlaneCurve a ⦋2⦌ :=
  bif o then
    ⟨8, ![⟨0, true, tag snk⟩, ⟨1, true, tag snk⟩, ⟨1, false, tag snk⟩, ⟨1, true, tag snk⟩,
      ⟨2, true, tag snk⟩, ⟨2, false, tag other⟩, ⟨1, false, tag other⟩, ⟨0, false, tag other⟩]⟩
  else
    ⟨8, ![⟨0, true, tag other⟩, ⟨1, true, tag other⟩, ⟨2, true, tag other⟩, ⟨2, false, tag snk⟩,
      ⟨1, false, tag snk⟩, ⟨1, true, tag snk⟩, ⟨1, false, tag snk⟩, ⟨0, false, tag snk⟩]⟩

theorem isValid_strandsOf (π : Fin 4 → Option (Fin a)) : (strandsOf π).IsValid where
  start _ _ := by
    simp only [Visit.inGap, strandsOf]
    split_ifs <;> simp [Canon.Planar.IsEndGap] <;> omega
  step _ _ _ := by
    right
    constructor <;> (simp only [Visit.inGap, Visit.outGap, strandsOf] ; split_ifs <;>
      simp [Canon.Planar.IsEndGap] <;> omega)

theorem isValid_strands (o : Bool) : (strands o).IsValid :=
  isValid_strandsOf _

theorem isValid_twoStrands (x y : Option (Fin a)) : (twoStrands x y).IsValid where
  start _ _ := by
    simp only [Visit.inGap]
    split_ifs <;> simp [Canon.Planar.IsEndGap, twoStrands]
  step _ _ _ := by
    right
    constructor <;> (simp only [Visit.inGap, Visit.outGap] ; split_ifs <;>
      simp [Canon.Planar.IsEndGap, twoStrands])

/-- The conditions on a curve over an arrow which restarts at ends or continues with one tag,
checked visit by visit. -/
theorem isValid_of_forall {b : SimplexCategory} (C : PlaneCurve a b)
    (h₀ : ∀ t : Fin C.length, (t : ℕ) = 0 → (C.visit t).inGap = 0)
    (h : ∀ s t : Fin C.length, (t : ℕ) = s + 1 →
      ((C.visit s).outGap = (C.visit t).inGap ∧ (C.visit s).tag = (C.visit t).tag) ∨
        ((C.visit s).outGap = 0 ∨ (C.visit s).outGap = b.len + 1) ∧
          ((C.visit t).inGap = 0 ∨ (C.visit t).inGap = b.len + 1)) : C.IsValid :=
  ⟨fun t ht => Or.inl (h₀ t ht), h⟩

theorem isValid_straightPair (x y : Option (Fin a)) : (straightPair x y).IsValid := by
  refine isValid_of_forall _ (fun t ht => ?_) fun s t h => ?_
  · obtain rfl : t = (0 : Fin 4) := Fin.ext ht
    rfl
  · fin_cases s <;> fin_cases t <;> simp [straightPair, Visit.inGap, Visit.outGap] at h ⊢

theorem isValid_cupSide (o : Bool) (str cup other : Option (Fin a)) :
    (cupSide o str cup other).IsValid := by
  refine isValid_of_forall _ (fun t ht => ?_) fun s t h => ?_
  · obtain rfl : t = (0 : Fin 6) := Fin.ext ht
    rfl
  · fin_cases s <;> fin_cases t <;> simp [cupSide, Visit.inGap, Visit.outGap] at h ⊢

theorem isValid_capSide (o : Bool) (cap str other : Option (Fin a)) :
    (capSide o cap str other).IsValid := by
  cases o <;> refine isValid_of_forall _ (fun t ht => ?_) fun s t h => ?_
  all_goals first
    | (obtain rfl : t = (0 : Fin 6) := Fin.ext ht; rfl)
    | (dsimp only [capSide, cond] at s t h ⊢
       fin_cases s <;> fin_cases t <;> simp [Visit.inGap, Visit.outGap] at h ⊢)

theorem isValid_zigzag (o : Bool) (snk other : Option (Fin a)) :
    (zigzag o snk other).IsValid := by
  cases o <;> refine isValid_of_forall _ (fun t ht => ?_) fun s t h => ?_
  all_goals first
    | (obtain rfl : t = (0 : Fin 8) := Fin.ext ht; rfl)
    | (dsimp only [zigzag, cond] at s t h ⊢
       fin_cases s <;> fin_cases t <;> simp [Visit.inGap, Visit.outGap] at h ⊢)

/-- Restriction of curves with tags read off their values. -/
def restrictsMk {b b' : SimplexCategory} {D : PlaneCurve a' b'} {C : PlaneCurve a b} {g : b' ⟶ b}
    {θ : ⦋a'⦌ ⟶ ⦋a⦌} (under : Fin D.length → Fin C.length)
    (hv : ∀ t, g.toOrderHom (D.visit t).vertex = (C.visit (under t)).vertex)
    (hu : ∀ t, (D.visit t).up = (C.visit (under t)).up)
    (ht : ∀ t, (D.visit t).tag.toFun 0 =
      ((C.visit (under t)).tag.toFun 0).bind (Canon.SegalGamma.ofSimplexHom θ).toFun)
    (ho : ∀ s t, s < t → under s < under t ∨ under s = under t ∧
      if (D.visit s).up then (D.visit s).vertex < (D.visit t).vertex
      else (D.visit t).vertex < (D.visit s).vertex)
    (hc : ∀ s u, g.toOrderHom u = (C.visit s).vertex →
      ∃ t, under t = s ∧ (D.visit t).vertex = u) :
    Curve.Restricts D C g (𝟙 _) (Canon.SegalGamma.ofSimplexHom θ) where
  under := under
  vertex_eq := hv
  up_eq := hu
  tag_eq t := tag_ext (by rw [Category.id_comp]; exact ht t)
  order := ho
  cover := hc

/-- The identity of a simplex keeps tags. -/
theorem bind_ofSimplexHom_id (i : Option (Fin a)) :
    i.bind (Canon.SegalGamma.ofSimplexHom (𝟙 ⦋a⦌)).toFun = i := by
  rw [show Canon.SegalGamma.ofSimplexHom (𝟙 ⦋a⦌) = 𝟙 _ from
    Canon.SegalGamma.ofSimplex.map_id (op ⦋a⦌)]
  cases i <;> rfl

/-- Strands push to strands. -/
def strandsPush (π : Fin 4 → Option (Fin a)) (θ : ⦋a'⦌ ⟶ ⦋a⦌) :
    Curve.Restricts (strandsOf fun t => (π t).bind (Canon.SegalGamma.ofSimplexHom θ).toFun)
      (strandsOf π) (𝟙 _) (𝟙 _) (Canon.SegalGamma.ofSimplexHom θ) :=
  restrictsMk id (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ h => Or.inl h)
    fun s _ h => ⟨s, rfl, h.symm⟩

section Faces

variable (o : Bool) (x y z : Option (Fin a))

/-- The tags above a cup between straight strands. -/
def cupTags : Fin 4 → Option (Fin a) := bif o then ![x, y, y, z] else ![z, y, y, x]

/-- The tags below a cap beside straight strands. -/
def capTags : Fin 4 → Option (Fin a) := bif o then ![x, x, y, z] else ![z, y, x, x]

/-- The two outer tags, in their order. -/
def outer : PlaneCurve a ⦋0⦌ := bif o then twoStrands x z else twoStrands z x

theorem isValid_outer : (outer o x z).IsValid := by
  cases o <;> exact isValid_twoStrands _ _

/-- Below a cup there are the two outer strands. -/
def cupSource : Curve.Restricts (outer o x z) (cupSide o x y z)
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 _) (Canon.SegalGamma.ofSimplexHom (𝟙 ⦋a⦌)) := by
  cases o <;> refine restrictsMk (![0, 5] : Fin 2 → Fin 6) ?_ ?_ ?_ ?_ ?_
  all_goals dsimp only [outer, twoStrands, cupSide, cond]
  all_goals first
    | (intro t; fin_cases t <;> first | rfl | exact (bind_ofSimplexHom_id _).symm)
    | (intro s t h; fin_cases s <;> fin_cases t <;> simp at h ⊢)

/-- Above a cup there are four strands. -/
def cupTarget : Curve.Restricts (strandsOf (cupTags o x y z)) (cupSide o x y z)
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 _) (Canon.SegalGamma.ofSimplexHom (𝟙 ⦋a⦌)) := by
  cases o <;> refine restrictsMk (![1, 2, 3, 4] : Fin 4 → Fin 6) ?_ ?_ ?_ ?_ ?_
  all_goals dsimp only [strandsOf, cupTags, cupSide, cond]
  all_goals first
    | (intro t; fin_cases t <;> first | rfl | exact (bind_ofSimplexHom_id _).symm)
    | (intro s t h; fin_cases s <;> fin_cases t <;> simp at h ⊢ <;> decide)

/-- Below a cap there are four strands. -/
def capSource : Curve.Restricts (strandsOf (capTags o x y z)) (capSide o x y z)
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 _) (Canon.SegalGamma.ofSimplexHom (𝟙 ⦋a⦌)) := by
  cases o
  · refine restrictsMk (![0, 3, 4, 5] : Fin 4 → Fin 6) ?_ ?_ ?_ ?_ ?_
    all_goals dsimp only [strandsOf, capTags, capSide, cond]
    all_goals first
      | (intro t; fin_cases t <;> first | rfl | exact (bind_ofSimplexHom_id _).symm)
      | (intro s t h; fin_cases s <;> fin_cases t <;> simp at h ⊢ <;> decide)
  · refine restrictsMk (![0, 1, 2, 5] : Fin 4 → Fin 6) ?_ ?_ ?_ ?_ ?_
    all_goals dsimp only [strandsOf, capTags, capSide, cond]
    all_goals first
      | (intro t; fin_cases t <;> first | rfl | exact (bind_ofSimplexHom_id _).symm)
      | (intro s t h; fin_cases s <;> fin_cases t <;> simp at h ⊢ <;> decide)

/-- Above a cap there are the two straight strands. -/
def capTarget : Curve.Restricts (outer o y z) (capSide o x y z)
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 _) (Canon.SegalGamma.ofSimplexHom (𝟙 ⦋a⦌)) := by
  cases o
  · refine restrictsMk (![1, 2] : Fin 2 → Fin 6) ?_ ?_ ?_ ?_ ?_
    all_goals dsimp only [outer, twoStrands, capSide, cond]
    all_goals first
      | (intro t; fin_cases t <;> first | rfl | exact (bind_ofSimplexHom_id _).symm)
      | (intro s t h; fin_cases s <;> fin_cases t <;> simp at h ⊢)
  · refine restrictsMk (![3, 4] : Fin 2 → Fin 6) ?_ ?_ ?_ ?_ ?_
    all_goals dsimp only [outer, twoStrands, capSide, cond]
    all_goals first
      | (intro t; fin_cases t <;> first | rfl | exact (bind_ofSimplexHom_id _).symm)
      | (intro s t h; fin_cases s <;> fin_cases t <;> simp at h ⊢)

variable {o} {x y z} {θ : ⦋a'⦌ ⟶ ⦋a⦌} {x' y' z' : Option (Fin a')}
  (hx : x.bind (Canon.SegalGamma.ofSimplexHom θ).toFun = x')
  (hy : y.bind (Canon.SegalGamma.ofSimplexHom θ).toFun = y')
  (hz : z.bind (Canon.SegalGamma.ofSimplexHom θ).toFun = z')

include hx hy hz

/-- Cups between straight strands push to such. -/
def cupPush : Curve.Restricts (cupSide o x' y' z') (cupSide o x y z) (𝟙 _) (𝟙 _)
    (Canon.SegalGamma.ofSimplexHom θ) := by
  refine restrictsMk (id : Fin 6 → Fin 6) (fun t => ?_) (fun t => ?_) (fun t => ?_)
    (fun _ _ h => Or.inl h) (fun s _ h => ⟨s, rfl, ?_⟩)
  all_goals subst hx hy hz
  all_goals cases o
  all_goals first
    | (fin_cases t <;> rfl)
    | (fin_cases s <;> exact h.symm)

/-- Caps beside straight strands push to such. -/
def capPush : Curve.Restricts (capSide o x' y' z') (capSide o x y z) (𝟙 _) (𝟙 _)
    (Canon.SegalGamma.ofSimplexHom θ) := by
  subst hx hy hz
  cases o
  all_goals
    refine restrictsMk (fun t => ⟨(t : ℕ), t.isLt⟩) (fun t => ?_) (fun t => ?_)
      (fun t => ?_) (fun _ _ h => Or.inl h) (fun s _ h => ⟨⟨(s : ℕ), s.isLt⟩, rfl, ?_⟩)
  all_goals first
    | (fin_cases t <;> rfl)
    | (fin_cases s <;> exact h.symm)

omit hx hy hz

/-- A straight pair is degenerate. -/
def straightPairDegenerate : Curve.Restricts (straightPair x z) (twoStrands x z)
    (SimplexCategory.σ 0) (𝟙 _) (Canon.SegalGamma.ofSimplexHom (𝟙 ⦋a⦌)) := by
  refine restrictsMk (![0, 0, 1, 1] : Fin 4 → Fin 2) ?_ ?_ ?_ ?_ ?_
  all_goals dsimp only [straightPair, twoStrands]
  · intro t; fin_cases t <;> rfl
  · intro t; fin_cases t <;> rfl
  · intro t; fin_cases t <;> exact (bind_ofSimplexHom_id _).symm
  · intro s t h; fin_cases s <;> fin_cases t <;> simp at h ⊢
  · intro s u _
    fin_cases s <;> fin_cases u
    exacts [⟨(0 : Fin 4), rfl, rfl⟩, ⟨(1 : Fin 4), rfl, rfl⟩, ⟨(3 : Fin 4), rfl, rfl⟩,
      ⟨(2 : Fin 4), rfl, rfl⟩]

end Faces

section Snake

variable (o : Bool) (x z : Option (Fin a))

/-- The straight pair with the strand tagged `x` in the place `o`. -/
def straightSide : PlaneCurve a ⦋1⦌ := bif o then straightPair x z else straightPair z x

theorem isValid_straightSide : (straightSide o x z).IsValid := by
  cases o <;> exact isValid_straightPair _ _

/-- The straight pair is degenerate, in either order. -/
def straightSideDegenerate : Curve.Restricts (straightSide o x z) (outer o x z)
    (SimplexCategory.σ 0) (𝟙 _) (Canon.SegalGamma.ofSimplexHom (𝟙 ⦋a⦌)) := by
  cases o <;> exact straightPairDegenerate

/-- The first half of a zigzag is a cup between straight strands. -/
def zigzagFirst : Curve.Restricts (cupSide o x x z) (zigzag o x z) (SimplexCategory.δ 2) (𝟙 _)
    (Canon.SegalGamma.ofSimplexHom (𝟙 ⦋a⦌)) := by
  cases o
  · refine restrictsMk (![0, 1, 4, 5, 6, 7] : Fin 6 → Fin 8) ?_ ?_ ?_ ?_ ?_
    all_goals dsimp only [cupSide, zigzag, cond]
    · intro t; fin_cases t <;> rfl
    · intro t; fin_cases t <;> rfl
    · intro t; fin_cases t <;> exact (bind_ofSimplexHom_id _).symm
    · intro s t h; fin_cases s <;> fin_cases t <;> simp at h ⊢
    · intro s u h
      fin_cases s <;> fin_cases u <;> first
        | exact absurd (congrArg Fin.val h) (Nat.ne_of_beq_eq_false rfl)
        | exact ⟨(0 : Fin 6), rfl, rfl⟩
        | exact ⟨(1 : Fin 6), rfl, rfl⟩
        | exact ⟨(2 : Fin 6), rfl, rfl⟩
        | exact ⟨(3 : Fin 6), rfl, rfl⟩
        | exact ⟨(4 : Fin 6), rfl, rfl⟩
        | exact ⟨(5 : Fin 6), rfl, rfl⟩
  · refine restrictsMk (![0, 1, 2, 3, 6, 7] : Fin 6 → Fin 8) ?_ ?_ ?_ ?_ ?_
    all_goals dsimp only [cupSide, zigzag, cond]
    · intro t; fin_cases t <;> rfl
    · intro t; fin_cases t <;> rfl
    · intro t; fin_cases t <;> exact (bind_ofSimplexHom_id _).symm
    · intro s t h; fin_cases s <;> fin_cases t <;> simp at h ⊢
    · intro s u h
      fin_cases s <;> fin_cases u <;> first
        | exact absurd (congrArg Fin.val h) (Nat.ne_of_beq_eq_false rfl)
        | exact ⟨(0 : Fin 6), rfl, rfl⟩
        | exact ⟨(1 : Fin 6), rfl, rfl⟩
        | exact ⟨(2 : Fin 6), rfl, rfl⟩
        | exact ⟨(3 : Fin 6), rfl, rfl⟩
        | exact ⟨(4 : Fin 6), rfl, rfl⟩
        | exact ⟨(5 : Fin 6), rfl, rfl⟩

/-- The second half of a zigzag is a cap beside straight strands. -/
def zigzagSecond : Curve.Restricts (capSide o x x z) (zigzag o x z) (SimplexCategory.δ 0) (𝟙 _)
    (Canon.SegalGamma.ofSimplexHom (𝟙 ⦋a⦌)) := by
  cases o
  all_goals refine restrictsMk (![1, 2, 3, 4, 5, 6] : Fin 6 → Fin 8) ?_ ?_ ?_ ?_ ?_
  all_goals dsimp only [capSide, zigzag, cond]
  all_goals first
    | (intro t; fin_cases t <;> first | rfl | exact (bind_ofSimplexHom_id _).symm)
    | (intro s u h
       fin_cases s <;> fin_cases u <;> first
        | exact absurd (congrArg Fin.val h) (Nat.ne_of_beq_eq_false rfl)
        | exact ⟨(0 : Fin 6), rfl, rfl⟩
        | exact ⟨(1 : Fin 6), rfl, rfl⟩
        | exact ⟨(2 : Fin 6), rfl, rfl⟩
        | exact ⟨(3 : Fin 6), rfl, rfl⟩
        | exact ⟨(4 : Fin 6), rfl, rfl⟩
        | exact ⟨(5 : Fin 6), rfl, rfl⟩)
    | (intro s t h; fin_cases s <;> fin_cases t <;> simp at h ⊢)

/-- The long side of a zigzag is a straight pair. -/
def zigzagLong : Curve.Restricts (straightSide o x z) (zigzag o x z) (SimplexCategory.δ 1) (𝟙 _)
    (Canon.SegalGamma.ofSimplexHom (𝟙 ⦋a⦌)) := by
  cases o
  · refine restrictsMk (![0, 2, 3, 7] : Fin 4 → Fin 8) ?_ ?_ ?_ ?_ ?_
    all_goals dsimp only [straightSide, straightPair, zigzag, cond]
    · intro t; fin_cases t <;> rfl
    · intro t; fin_cases t <;> rfl
    · intro t; fin_cases t <;> exact (bind_ofSimplexHom_id _).symm
    · intro s t h; fin_cases s <;> fin_cases t <;> simp at h ⊢
    · intro s u h
      fin_cases s <;> fin_cases u <;> first
        | exact absurd (congrArg Fin.val h) (Nat.ne_of_beq_eq_false rfl)
        | exact ⟨(0 : Fin 4), rfl, rfl⟩
        | exact ⟨(1 : Fin 4), rfl, rfl⟩
        | exact ⟨(2 : Fin 4), rfl, rfl⟩
        | exact ⟨(3 : Fin 4), rfl, rfl⟩
  · refine restrictsMk (![0, 4, 5, 7] : Fin 4 → Fin 8) ?_ ?_ ?_ ?_ ?_
    all_goals dsimp only [straightSide, straightPair, zigzag, cond]
    · intro t; fin_cases t <;> rfl
    · intro t; fin_cases t <;> rfl
    · intro t; fin_cases t <;> exact (bind_ofSimplexHom_id _).symm
    · intro s t h; fin_cases s <;> fin_cases t <;> simp at h ⊢
    · intro s u h
      fin_cases s <;> fin_cases u <;> first
        | exact absurd (congrArg Fin.val h) (Nat.ne_of_beq_eq_false rfl)
        | exact ⟨(0 : Fin 4), rfl, rfl⟩
        | exact ⟨(1 : Fin 4), rfl, rfl⟩
        | exact ⟨(2 : Fin 4), rfl, rfl⟩
        | exact ⟨(3 : Fin 4), rfl, rfl⟩

/-- Deleting visits given by their kept ones. -/
def deletesMk {b : SimplexCategory} {D C : PlaneCurve a b} (keep : Fin D.length → Fin C.length)
    (hm : StrictMono keep) (hv : ∀ t, C.visit (keep t) = D.visit t)
    (hk : ∀ s, (∀ t, keep t ≠ s) → (C.visit s).tag.toFun 0 = none) : Curve.Deletes D C :=
  ⟨keep, hm, hv, fun s h c => by rw [Subsingleton.elim (α := Fin 1) c 0]; exact hk s h⟩

/-- A cup tagged by the base point deletes to a straight pair. -/
def cupDeletes : Curve.Deletes (straightSide o x z) (cupSide o x none z) := by
  cases o <;> refine deletesMk (![0, 1, 4, 5] : Fin 4 → Fin 6)
      (show StrictMono (![0, 1, 4, 5] : Fin 4 → Fin 6) by decide) ?_ ?_
  all_goals dsimp only [straightSide, straightPair, cupSide, cond]
  all_goals first
    | (intro t; fin_cases t <;> rfl)
    | (intro s h; fin_cases s <;> first
        | rfl
        | exact (h (0 : Fin 4) rfl).elim
        | exact (h (1 : Fin 4) rfl).elim
        | exact (h (2 : Fin 4) rfl).elim
        | exact (h (3 : Fin 4) rfl).elim)

/-- A cap tagged by the base point deletes to a straight pair. -/
def capDeletes : Curve.Deletes (straightSide o x z) (capSide o none x z) := by
  cases o
  · refine deletesMk (![0, 1, 2, 3] : Fin 4 → Fin 6)
      (show StrictMono (![0, 1, 2, 3] : Fin 4 → Fin 6) by decide) ?_ ?_
    all_goals dsimp only [straightSide, straightPair, capSide, cond]
    · intro t; fin_cases t <;> rfl
    · intro s h; fin_cases s <;> first
        | rfl
        | exact (h (0 : Fin 4) rfl).elim
        | exact (h (1 : Fin 4) rfl).elim
        | exact (h (2 : Fin 4) rfl).elim
        | exact (h (3 : Fin 4) rfl).elim
  · refine deletesMk (![2, 3, 4, 5] : Fin 4 → Fin 6)
      (show StrictMono (![2, 3, 4, 5] : Fin 4 → Fin 6) by decide) ?_ ?_
    all_goals dsimp only [straightSide, straightPair, capSide, cond]
    · intro t; fin_cases t <;> rfl
    · intro s h; fin_cases s <;> first
        | rfl
        | exact (h (0 : Fin 4) rfl).elim
        | exact (h (1 : Fin 4) rfl).elim
        | exact (h (2 : Fin 4) rfl).elim
        | exact (h (3 : Fin 4) rfl).elim

end Snake

/-- Strands with one tag away from the base point delete to a straight curve or a reversed one. -/
def strandDeletes (π : Fin 4 → Option (Fin a)) (t₀ : Fin 4) (h : ∀ t, t ≠ t₀ → π t = none) :
    Curve.Deletes (bif (t₀ : ℕ) % 2 == 0 then Curve.straight (tag (π t₀))
      else Curve.reversed (tag (π t₀))) (strandsOf π) := by
  cases e : (t₀ : ℕ) % 2 == 0
  all_goals dsimp only [cond]
  all_goals refine deletesMk (fun _ => t₀) (fun s t hst => ?_) (fun t => ?_) (fun s hs => ?_)
  all_goals first
    | exact absurd (Subsingleton.elim (α := Fin 1) s t) hst.ne
    | exact h s (fun e' => hs ⟨0, Nat.one_pos⟩ e'.symm)
    | simp only [strandsOf, Curve.straight, Curve.reversed, e]

/-- Strands tagged by the base point delete to the empty curve. -/
def emptyDeletes {b : SimplexCategory} (C : PlaneCurve a b)
    (h : ∀ t, (C.visit t).tag.toFun 0 = none) : Curve.Deletes (Curve.empty _ _ b) C :=
  deletesMk (fun t => t.elim0) (fun t => t.elim0) (fun t => t.elim0) fun s _ => h s

end HigherCat.Bridge.DualsShapes
