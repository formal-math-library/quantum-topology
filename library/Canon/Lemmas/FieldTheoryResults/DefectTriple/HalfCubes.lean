/-
Unions of cubes some of which are half open.
-/
import Canon.Lemmas.ChainFactorization.CubeProduct
import Canon.Lemmas.ChainFactorization.OperadicNerveFunctor
import Canon.Lemmas.FactorizationHomology.CubeFamiliesMonoidal

/-!
# Unions of plain and half open cubes

A half open cube is a cube that reaches the end of the first coordinate: an embedding takes it to
a half open cube and keeps this end.  In dimension one these are the intervals of a left module,
the module sitting at the right end.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.HalfCubes d`: the topological category, in dimension `d + 1`.
* `FieldTheoryResults.DefectTriple.HalfCubes.ofData`: the morphism with given targets and coefficients.
* `FieldTheoryResults.DefectTriple.HalfCubes.forget`, `FieldTheoryResults.DefectTriple.HalfCubes.plain`: the
  functors to and from unions of cubes.
-/

open CategoryTheory Topology FactorizationHomology InfinityCat ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {d : ℕ}

/-- The coefficients of the identity are those of the identity map. -/
theorem rectPart_id {n k : ℕ} (he : (Emb1.id (Sum.inl k : Piece n)).IsRect) (c : Fin k) :
    rectPart _ he c = RectMap.one := by
  refine Subtype.ext (rectCoeffs_eq _ he (c' := c) fun y => ?_).2
  rw [RectMap.apply_one]
  rfl

/-- The target cube under a composite is the target of the target. -/
theorem rectTarget_comp {n k l m : ℕ} (e : Emb1 (Sum.inl k : Piece n) (Sum.inl l))
    (e' : Emb1 (Sum.inl l : Piece n) (Sum.inl m)) (he : e.IsRect) (he' : e'.IsRect) (c : Fin k) :
    rectTarget (e'.comp e) c = rectTarget e' (rectTarget e c) := by
  show (e'.map (e.map (c, Cube.const 0 (by norm_num)))).1 = _
  rw [map_eq_rectPart e he, map_eq_rectPart e' he']

/-- The coefficients of a composite are the composites of the coefficients. -/
theorem rectPart_comp {n k l m : ℕ} (e : Emb1 (Sum.inl k : Piece n) (Sum.inl l))
    (e' : Emb1 (Sum.inl l : Piece n) (Sum.inl m)) (he : e.IsRect) (he' : e'.IsRect)
    (hc : (e'.comp e).IsRect) (c : Fin k) :
    rectPart _ hc c = (rectPart e' he' (rectTarget e c)).comp (rectPart e he c) := by
  refine Subtype.ext (rectCoeffs_eq _ hc (c' := rectTarget e' (rectTarget e c)) fun y => ?_).2
  rw [RectMap.apply_comp, ← map_eq_rectPart, ← map_eq_rectPart]
  rfl

/-- A finite union of cubes of dimension `d + 1`, some of them half open in the first
coordinate: their number and which are half open. -/
structure HalfCubes (d : ℕ) : Type 1 where
  /-- The number of cubes. -/
  card : ℕ
  /-- Which cubes are half open. -/
  marked : Fin card → Bool

namespace HalfCubes

/-- A rectilinear embedding takes half open cubes to half open cubes and keeps their end. -/
def KeepsEnd (a b : HalfCubes d) (e : Emb1 (Sum.inl a.card : Piece (d + 1)) (Sum.inl b.card))
    (he : e.IsRect) : Prop :=
  ∀ c : Fin a.card, a.marked c = true → b.marked (rectTarget e c) = true ∧
    (rectPart e he c).scale 0 + (rectPart e he c).shift 0 = 1

/-- The rectilinear embeddings that keep the ends of the half open cubes. -/
abbrev IsHalfEmbedding (a b : HalfCubes d)
    (e : Emb1 (Sum.inl a.card : Piece (d + 1)) (Sum.inl b.card)) : Prop :=
  ∃ he : e.IsRect, KeepsEnd a b e he

/-- The identity keeps the ends. -/
theorem isHalfEmbedding_id (a : HalfCubes d) : IsHalfEmbedding a a (Emb1.id _) := by
  have he : (Emb1.id (Sum.inl a.card : Piece (d + 1))).IsRect := IsRectPair.id _
  refine ⟨he, fun c hc => ⟨hc, ?_⟩⟩
  rw [rectPart_id]
  simp

/-- A composite of embeddings that keep the ends keeps the ends. -/
theorem IsHalfEmbedding.comp {a b c : HalfCubes d}
    {e : Emb1 (Sum.inl a.card : Piece (d + 1)) (Sum.inl b.card)}
    {e' : Emb1 (Sum.inl b.card : Piece (d + 1)) (Sum.inl c.card)}
    (hf : IsHalfEmbedding a b e) (hg : IsHalfEmbedding b c e') :
    IsHalfEmbedding a c (e'.comp e) := by
  obtain ⟨he, hf⟩ := hf
  obtain ⟨he', hg⟩ := hg
  have hc : (e'.comp e).IsRect := (EmbClass.rect (d + 1)).comp_mem (e := e) (e' := e') he he'
  refine ⟨hc, fun i hi => ?_⟩
  obtain ⟨h₁, h₂⟩ := hf i hi
  obtain ⟨h₃, h₄⟩ := hg _ h₁
  rw [rectTarget_comp e e' he he', rectPart_comp e e' he he', RectMap.scale_comp,
    RectMap.shift_comp]
  exact ⟨h₃, by linear_combination (rectPart e' he' (rectTarget e i)).scale 0 * h₂ + h₄⟩

instance instCategory : Category.{0} (HalfCubes d) where
  Hom a b := {e : Emb1 (Sum.inl a.card : Piece (d + 1)) (Sum.inl b.card) // IsHalfEmbedding a b e}
  id a := ⟨Emb1.id _, isHalfEmbedding_id a⟩
  comp f g := ⟨g.1.comp f.1, f.2.comp g.2⟩
  id_comp f := Subtype.ext (Emb1.comp_id f.1)
  comp_id f := Subtype.ext (Emb1.id_comp f.1)
  assoc f g h := Subtype.ext (Emb1.comp_assoc h.1 g.1 f.1).symm

instance instTopologicalSpaceHom (a b : HalfCubes d) : TopologicalSpace (a ⟶ b) :=
  inferInstanceAs (TopologicalSpace
    {e : Emb1 (Sum.inl a.card : Piece (d + 1)) (Sum.inl b.card) // IsHalfEmbedding a b e})

/-- Composition is continuous. -/
theorem continuous_comp (a b c : HalfCubes d) :
    Continuous fun p : (a ⟶ b) × (b ⟶ c) => p.1 ≫ p.2 :=
  Continuous.subtype_mk ((Emb1.continuous_comp _ _ _).comp
    ((continuous_subtype_val.comp continuous_snd).prodMk
      (continuous_subtype_val.comp continuous_fst))) _

variable (d) in
/-- The functor that forgets which cubes are half open. -/
def forget : HalfCubes d ⥤ CubeObj (d + 1) where
  obj a := ULift.up a.card
  map f := ⟨f.1, f.2.1⟩

/-- Forgetting is continuous on morphisms. -/
theorem continuous_forget_map (a b : HalfCubes d) :
    Continuous fun f : a ⟶ b => (forget d).map f :=
  continuous_subtype_val.subtype_mk _

variable (d) in
/-- The points of the cubes. -/
def points : HalfCubes d ⥤ Type :=
  forget d ⋙ CubeObj.points (d + 1)

/-- Forgetting keeps embeddings disjoint. -/
theorem keepsDisjoint_forget :
    KeepsDisjoint (points d) (CubeObj.points (d + 1)) (forget d) :=
  ⟨fun _ h => h, fun _ _ h => h⟩

variable (d) in
/-- Unions of cubes as unions without a half open cube. -/
def plain : CubeObj (d + 1) ⥤ HalfCubes d where
  obj a := ⟨a.down, fun _ => false⟩
  map f := ⟨f.1, f.2, fun _ h => absurd h Bool.false_ne_true⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Unions without a half open cube are included continuously. -/
theorem continuous_plain_map (a b : CubeObj (d + 1)) :
    Continuous fun f : a ⟶ b => (plain d).map f :=
  continuous_subtype_val.subtype_mk _

/-- Unions without a half open cube are included keeping disjointness. -/
theorem keepsDisjoint_plain :
    KeepsDisjoint (CubeObj.points (d + 1)) (points d) (plain d) :=
  ⟨fun _ h => h, fun _ _ h => h⟩

/-! ### Morphisms by their coefficients -/

/-- The cube of the target into which a cube is sent. -/
def target {a b : HalfCubes d} (f : a ⟶ b) (c : Fin a.card) : Fin b.card :=
  rectTarget f.1 c

/-- The rectilinear map that a morphism is on a cube. -/
def part {a b : HalfCubes d} (f : a ⟶ b) (c : Fin a.card) : RectMap (d + 1) :=
  rectPart f.1 f.2.1 c

/-- A morphism is, on each cube, its part into its target. -/
theorem map_points {a b : HalfCubes d} (f : a ⟶ b) (c : Fin a.card) (y : Cube (d + 1)) :
    f.1.map (c, y) = (target f c, (part f c).apply y) :=
  map_eq_rectPart f.1 f.2.1 c y

/-- A half open cube goes to a half open cube. -/
theorem marked_target {a b : HalfCubes d} (f : a ⟶ b) {c : Fin a.card}
    (hc : a.marked c = true) : b.marked (target f c) = true :=
  (f.2.2 c hc).1

/-- A half open cube keeps its end. -/
theorem part_end {a b : HalfCubes d} (f : a ⟶ b) {c : Fin a.card} (hc : a.marked c = true) :
    (part f c).scale 0 + (part f c).shift 0 = 1 :=
  (f.2.2 c hc).2

/-- The target of a composite. -/
theorem target_comp {a b c : HalfCubes d} (f : a ⟶ b) (g : b ⟶ c) (i : Fin a.card) :
    target (f ≫ g) i = target g (target f i) :=
  rectTarget_comp f.1 g.1 f.2.1 g.2.1 i

/-- The part of a composite. -/
theorem part_comp {a b c : HalfCubes d} (f : a ⟶ b) (g : b ⟶ c) (i : Fin a.card) :
    part (f ≫ g) i = (part g (target f i)).comp (part f i) :=
  rectPart_comp f.1 g.1 f.2.1 g.2.1 _ i

/-- The target of the identity. -/
theorem target_id (a : HalfCubes d) (i : Fin a.card) : target (𝟙 a) i = i :=
  rfl

/-- The part of the identity. -/
theorem part_id (a : HalfCubes d) (i : Fin a.card) : part (𝟙 a) i = RectMap.one :=
  rectPart_id _ i

/-- The target is continuous. -/
theorem continuous_target {a b : HalfCubes d} (c : Fin a.card) :
    Continuous fun f : a ⟶ b => target f c :=
  (continuous_rectTarget c).comp continuous_subtype_val

/-- The part is continuous. -/
theorem continuous_part {a b : HalfCubes d} (c : Fin a.card) :
    Continuous fun f : a ⟶ b => part f c :=
  (continuous_rectPart c).comp
    (continuous_subtype_val.subtype_mk fun f : a ⟶ b => f.2.1)

/-- Two morphisms with the same targets and parts are equal. -/
theorem hom_ext {a b : HalfCubes d} {f g : a ⟶ b} (h₁ : ∀ c, target f c = target g c)
    (h₂ : ∀ c, part f c = part g c) : f = g := by
  refine Subtype.ext (Emb1.eq_of_isRect_of_map_eq f.2.1 g.2.1
    (ContinuousMap.ext fun p => ?_))
  obtain ⟨c, y⟩ := p
  rw [map_points f, map_points g, h₁, h₂]

/-- The morphism with given targets and parts. -/
def ofData (a b : HalfCubes d) (c' : Fin a.card → Fin b.card)
    (ρ : Fin a.card → RectMap (d + 1)) (h : Function.Injective (rectMap c' ρ))
    (he : ∀ c, a.marked c = true →
      b.marked (c' c) = true ∧ (ρ c).scale 0 + (ρ c).shift 0 = 1) : a ⟶ b :=
  ⟨ofRectData c' ρ h, isRect_ofRectData c' ρ h, fun c hc => by
    have hr := rectCoeffs_eq (ofRectData c' ρ h) (isRect_ofRectData c' ρ h)
      (c := c) (c' := c' c) (ρ := ρ c) fun _ => rfl
    refine ⟨?_, ?_⟩
    · rw [show rectTarget _ c = c' c from hr.1]
      exact (he c hc).1
    · rw [show rectPart (ofRectData c' ρ h) (isRect_ofRectData c' ρ h) c = ρ c from
        Subtype.ext hr.2]
      exact (he c hc).2⟩

/-- The target of the morphism with given targets and parts. -/
theorem target_ofData (a b : HalfCubes d) (c' : Fin a.card → Fin b.card)
    (ρ : Fin a.card → RectMap (d + 1)) (h : Function.Injective (rectMap c' ρ))
    (he : ∀ c, a.marked c = true →
      b.marked (c' c) = true ∧ (ρ c).scale 0 + (ρ c).shift 0 = 1) (c : Fin a.card) :
    target (ofData a b c' ρ h he) c = c' c :=
  (rectCoeffs_eq (ofRectData c' ρ h) (isRect_ofRectData c' ρ h) (c := c) (c' := c' c) (ρ := ρ c)
    fun _ => rfl).1

/-- The part of the morphism with given targets and parts. -/
theorem part_ofData (a b : HalfCubes d) (c' : Fin a.card → Fin b.card)
    (ρ : Fin a.card → RectMap (d + 1)) (h : Function.Injective (rectMap c' ρ))
    (he : ∀ c, a.marked c = true →
      b.marked (c' c) = true ∧ (ρ c).scale 0 + (ρ c).shift 0 = 1) (c : Fin a.card) :
    part (ofData a b c' ρ h he) c = ρ c :=
  Subtype.ext
    (rectCoeffs_eq (ofRectData c' ρ h) (isRect_ofRectData c' ρ h) (c := c) (c' := c' c) (ρ := ρ c)
      fun _ => rfl).2

/-- The morphism with given targets and parts depends continuously on them. -/
theorem continuous_ofData {T : Type*} [TopologicalSpace T] (a b : HalfCubes d)
    (c' : Fin a.card → Fin b.card) (ρ : T → Fin a.card → RectMap (d + 1))
    (hρ : ∀ c, Continuous fun t => ρ t c) (h : ∀ t, Function.Injective (rectMap c' (ρ t)))
    (he : ∀ t c, a.marked c = true →
      b.marked (c' c) = true ∧ (ρ t c).scale 0 + (ρ t c).shift 0 = 1) :
    Continuous fun t => ofData a b c' (ρ t) (h t) (he t) :=
  (continuous_ofRectData (fun _ => c') ρ (fun _ => continuous_const) hρ h).subtype_mk _

end HalfCubes

end FieldTheoryResults.DefectTriple
