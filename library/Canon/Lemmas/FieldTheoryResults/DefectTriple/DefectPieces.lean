/-
Pieces with a marked subset and a tag, and their formal unions.
-/
import Canon.ChainFactorization.Collar
import Canon.ChainFactorization.MarkedCubes
import Canon.Lemmas.FieldTheoryResults.DefectTriple.FormalUnion

/-!
# Pieces of framed manifolds with a marked subset

A piece with a marked subset is a union of cubes or a framed manifold with a subset standing for
the submanifold; it may be tagged as split, and then only split pieces of its own kind are
embedded in it.  Embeddings keep the marked subsets and, along them, the subspace `ℝ^d` of the
framings.  The formal unions of these pieces contain the disks with a marked subspace and the
collars of the subspace, so algebras on the disks extend to them.

See more: Ayala–Francis–Tanaka, *Factorization homology of stratified spaces*, Proposition 4.8.

## Main definitions

* `FieldTheoryResults.DefectTriple.DefectPiece d n`: the topological category, with `points`.
* `FieldTheoryResults.DefectTriple.DefectPiece.cube`, `collarPiece`: one cube, and the collar of one cube.
* `FieldTheoryResults.DefectTriple.DefectPiece.IsDisk`, `IsSplitDisk`: the cubes, and the split ones.
-/

open CategoryTheory Topology FactorizationHomology ChainFactorization InfinityCat
open scoped unitInterval

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- A nonempty piece with a marked subset, its kind and a tag saying whether it is split. -/
structure DefectPiece (d n : ℕ) : Type 1 where
  /-- The piece. -/
  piece : Piece n
  /-- The marked subset. -/
  sub : Set piece.pts
  /-- Whether the piece is of the marked kind. -/
  marked : Bool
  /-- Whether the piece is split. -/
  split : Bool
  /-- The piece is nonempty, so that a morphism of unions knows where each piece goes. -/
  nonempty : Nonempty piece.pts

namespace DefectPiece

variable {d n : ℕ}

/-- An embedding of pieces keeps the marked subsets with the subspace of the framings along them,
and sends only split pieces of the same kind into split pieces. -/
def IsAdmissible (a b : DefectPiece d n) (e : Emb1 a.piece b.piece) : Prop :=
  (∀ p, e.map p ∈ b.sub ↔ p ∈ a.sub) ∧
    (∀ p ∈ a.sub, ∀ t : I, Set.MapsTo ((e.path (p, t) : GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
      (axis d n) (axis d n)) ∧
    (b.split = true → a.split = true ∧ a.marked = b.marked)

/-- The identity is admissible. -/
theorem isAdmissible_id (a : DefectPiece d n) : IsAdmissible a a (Emb1.id _) :=
  ⟨fun _ => Iff.rfl, fun _ _ _ _ h => h, fun h => ⟨h, rfl⟩⟩

/-- A composite of admissible embeddings is admissible. -/
theorem IsAdmissible.comp {a b c : DefectPiece d n} {e : Emb1 a.piece b.piece}
    {e' : Emb1 b.piece c.piece} (h : IsAdmissible a b e) (h' : IsAdmissible b c e') :
    IsAdmissible a c (e'.comp e) := by
  refine ⟨fun p => (h'.1 (e.map p)).trans (h.1 p), fun p hp t v hv => ?_, fun hc => ?_⟩
  · rw [Emb1.comp_path_apply]
    exact h'.2.1 (e.map p) ((h.1 p).2 hp) t (h.2.1 p hp t hv)
  · obtain ⟨hb, hbc⟩ := h'.2.2 hc
    obtain ⟨ha, hab⟩ := h.2.2 hb
    exact ⟨ha, hab.trans hbc⟩

instance instCategory : Category.{0} (DefectPiece d n) where
  Hom a b := {e : Emb1 a.piece b.piece // IsAdmissible a b e}
  id a := ⟨Emb1.id _, isAdmissible_id a⟩
  comp f g := ⟨g.1.comp f.1, f.2.comp g.2⟩
  id_comp f := Subtype.ext (Emb1.comp_id f.1)
  comp_id f := Subtype.ext (Emb1.id_comp f.1)
  assoc f g h := Subtype.ext (Emb1.comp_assoc h.1 g.1 f.1).symm

instance instTopologicalSpaceHom (a b : DefectPiece d n) : TopologicalSpace (a ⟶ b) :=
  inferInstanceAs (TopologicalSpace {e : Emb1 a.piece b.piece // IsAdmissible a b e})

/-- Composition is continuous. -/
theorem continuous_comp (a b c : DefectPiece d n) :
    Continuous fun p : (a ⟶ b) × (b ⟶ c) => p.1 ≫ p.2 :=
  Continuous.subtype_mk ((Emb1.continuous_comp _ _ _).comp
    ((continuous_subtype_val.comp continuous_snd).prodMk
      (continuous_subtype_val.comp continuous_fst))) _

variable (d n) in
/-- The points of a piece. -/
def points : DefectPiece d n ⥤ Type where
  obj a := a.piece.pts
  map f := ↾fun p => f.1.map p
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Embeddings are injective on points. -/
theorem injective_map {a b : DefectPiece d n} (f : a ⟶ b) :
    Function.Injective ((points d n).map f) :=
  f.1.injective_map

variable (d n) in
/-- One cube, plain or marked, split or not. -/
abbrev cube (marked split : Bool) : DefectPiece d n :=
  ⟨Sum.inl 1, MarkedCubes.submanifold (d := d) ⟨1, fun _ => marked⟩, marked, split,
    ⟨(0, ⟨0, fun _ => by simp⟩)⟩⟩

/-- The collar of one cube is nonempty in positive codimension. -/
theorem nonempty_collar (h : d < n) : Nonempty (collar h.le 1).support := by
  have he : SliceExtension.rest d n (Pi.single (⟨n - 1, by omega⟩ : Fin n) (1 : ℝ)) ≠ 0 := by
    intro e
    have e' := congrFun e ⟨n - 1, by omega⟩
    rw [SliceExtension.rest_apply, if_neg (not_lt.2 (Nat.le_sub_one_of_lt h)),
      Pi.single_eq_same] at e'
    exact one_ne_zero e'
  refine ⟨⟨(0, Collar.place 0 (Pi.single (⟨n - 1, by omega⟩ : Fin n) (1 : ℝ))),
    Collar.mem_support_collar.2 ⟨rfl, Collar.rest_place_ne_zero 0 he, 0, fun j => ?_⟩⟩⟩
  rw [Collar.coords_place h.le 0 he]
  simp [Collar.shift, Fin.cons]
  cases j using Fin.cases <;> simp

/-- The collar of one cube, without marked subset and tagged as split, so that exactly the split
plain cubes are embedded in it. -/
abbrev collarPiece (h : d < n) : DefectPiece d n :=
  ⟨Sum.inr (collar h.le 1), ∅, false, true, nonempty_collar h⟩

/-- The piece is isomorphic to a cube with its standard marked subset. -/
def IsDisk (a : DefectPiece d n) : Prop :=
  ∃ m s, Nonempty (a ≅ cube d n m s)

/-- The piece is isomorphic to a split cube. -/
def IsSplitDisk (a : DefectPiece d n) : Prop :=
  ∃ m, Nonempty (a ≅ cube d n m true)

/-- A split cube is a cube. -/
theorem IsSplitDisk.isDisk {a : DefectPiece d n} (h : IsSplitDisk a) : IsDisk a :=
  h.elim fun m hm => ⟨m, true, hm⟩

/-- A piece isomorphic to a disk is a disk. -/
theorem IsDisk.of_iso {a b : DefectPiece d n} (e : Nonempty (a ≅ b)) (h : IsDisk a) : IsDisk b :=
  let ⟨m, s, ⟨f⟩⟩ := h
  e.elim fun e => ⟨m, s, ⟨e.symm ≪≫ f⟩⟩

/-- A piece isomorphic to a split disk is a split disk. -/
theorem IsSplitDisk.of_iso {a b : DefectPiece d n} (e : Nonempty (a ≅ b)) (h : IsSplitDisk a) :
    IsSplitDisk b :=
  let ⟨m, ⟨f⟩⟩ := h
  e.elim fun e => ⟨m, ⟨e.symm ≪≫ f⟩⟩

/-- A piece in a split piece is split and of its kind. -/
theorem split_of_hom {a b : DefectPiece d n} (f : a ⟶ b) (hb : b.split = true) :
    a.split = true ∧ a.marked = b.marked :=
  f.2.2.2 hb

/-- The pieces form a small category. -/
instance small : Small.{0} (DefectPiece d n) :=
  small_of_injective (β := Σ p : Piece n, Set p.pts × Bool × Bool)
    (f := fun a => ⟨a.piece, a.sub, a.marked, a.split⟩)
    fun ⟨p, s, m, t, _⟩ ⟨p', s', m', t', _⟩ h => by
      obtain ⟨rfl, h⟩ := Sigma.mk.inj h
      obtain ⟨rfl, h⟩ := Prod.mk.inj (eq_of_heq h)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rfl

end DefectPiece

variable (d n : ℕ)

/-- The finite formal unions of pieces with a marked subset. -/
abbrev DefectUnion : Type 1 :=
  FormalUnion (DefectPiece.points d n)

variable {d n}

/-- All pieces of the union have the property. -/
def DefectUnion.All (P : DefectPiece d n → Prop) (a : DefectUnion d n) : Prop :=
  ∀ i, P (a.atom i)

instance DefectUnion.small : Small.{0} (DefectUnion d n) :=
  small_of_injective (β := Σ k : ℕ, Fin k → Shrink.{0} (DefectPiece d n))
    (f := fun a => ⟨a.card, fun i => equivShrink _ (a.atom i)⟩)
    fun ⟨k, f⟩ ⟨k', f'⟩ h => by
      obtain ⟨rfl, h⟩ := Sigma.mk.inj h
      exact congrArg (FormalUnion.mk k)
        (funext fun i => (equivShrink _).injective (congrFun (eq_of_heq h) i))

end FieldTheoryResults.DefectTriple

end
