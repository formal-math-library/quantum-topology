/-
Pieces of framed manifolds as formal unions of one split plain piece.
-/
import Canon.Lemmas.FactorizationHomology.Properties.Lift
import Canon.Lemmas.FieldTheoryResults.DefectTriple.DefectPieces

/-!
# Pieces as formal unions, and their parts

A piece of a framed manifold, without marked subset and tagged as split, is a formal union: of one
piece, or of none if it is empty.  Pieces making it their union merge into it, and composition
with the merging is a homeomorphism on the spaces of maps out of unions of connected pieces, as a
connected piece lands in one part.

See more: Ayala–Francis–Tanaka, *Factorization homology of stratified spaces*, Proposition 4.8.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.pieceUnions d n`: the functor, with `keepsDisjoint` and continuity.
* `FieldTheoryResults.DefectTriple.mergeParts`: parts merged into their union.
* `FieldTheoryResults.DefectTriple.isHomeomorph_comp_mergeParts`: composition with the merging.
-/

open CategoryTheory Topology Set FactorizationHomology ChainFactorization InfinityCat
open scoped unitInterval

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {d n : ℕ}

namespace DefectPiece

/-- The pieces without marked subset that are plain and split. -/
def IsPlainSplit (a : DefectPiece d n) : Prop :=
  a.sub = ∅ ∧ a.marked = false ∧ a.split = true

/-- A nonempty piece without marked subset, plain and split. -/
abbrev plainSplit (P : Piece n) (hP : Nonempty P.pts) : DefectPiece d n :=
  ⟨P, ∅, false, true, hP⟩

/-- A plain split piece is one. -/
theorem isPlainSplit_plainSplit (P : Piece n) (hP : Nonempty P.pts) :
    IsPlainSplit (plainSplit (d := d) P hP) :=
  ⟨rfl, rfl, rfl⟩

/-- All embeddings of plain split pieces are admissible. -/
theorem IsPlainSplit.isAdmissible {a b : DefectPiece d n} (ha : IsPlainSplit a)
    (hb : IsPlainSplit b) (e : Emb1 a.piece b.piece) : IsAdmissible a b e := by
  refine ⟨fun p => ?_, fun p hp => ?_, fun _ => ⟨ha.2.2, ha.2.1.trans hb.2.1.symm⟩⟩
  · rw [ha.1, hb.1]
    simp
  · rw [ha.1] at hp
    exact hp.elim

/-- What maps to a plain split piece is plain split. -/
theorem IsPlainSplit.of_hom {a b : DefectPiece d n} (f : a ⟶ b) (hb : IsPlainSplit b) :
    IsPlainSplit a := by
  obtain ⟨hs, hm⟩ := f.2.2.2 hb.2.2
  refine ⟨eq_empty_of_forall_notMem fun p hp => ?_, hm.trans hb.2.1, hs⟩
  exact (eq_empty_iff_forall_notMem.1 hb.1 _) ((f.2.1 p).2 hp)

end DefectPiece

open DefectPiece (plainSplit IsPlainSplit)

/-! ### Pieces as unions -/

variable (d) in
open Classical in
/-- A piece as a formal union of one plain split piece, or of none if it is empty. -/
abbrev pieceUnion (P : Piece n) : DefectUnion d n :=
  ⟨if Nonempty P.pts then 1 else 0, fun i => plainSplit P (by
    by_contra hP
    have := i.isLt
    simp [if_neg hP] at this)⟩

/-- The union of a piece has at most one piece. -/
theorem subsingleton_pieceUnion (P : Piece n) : Subsingleton (Fin (pieceUnion d P).card) := by
  refine ⟨fun i j => Fin.ext ?_⟩
  have hi := i.isLt
  have hj := j.isLt
  by_cases hP : Nonempty P.pts <;> simp [hP] at hi hj
  omega

/-- The place of the piece, for a piece with a point. -/
def pieceIndex (P : Piece n) (hP : Nonempty P.pts) : Fin (pieceUnion d P).card :=
  ⟨0, by simp [hP]⟩

/-- An embedding as a component of a morphism. -/
def unionComponent {a : DefectPiece d n} {P : Piece n} (ha : IsPlainSplit a)
    (e : Emb1 a.piece P) :
    Σ j : Fin (pieceUnion d P).card, (a ⟶ (pieceUnion d P).atom j) :=
  ⟨pieceIndex P (a.nonempty.map e.map),
    ⟨e, ha.isAdmissible (DefectPiece.isPlainSplit_plainSplit P _) e⟩⟩

/-- Components in a piece are given by their embeddings. -/
theorem eq_unionComponent {a : DefectPiece d n} {P : Piece n}
    (c : Σ j : Fin (pieceUnion d P).card, (a ⟶ (pieceUnion d P).atom j)) :
    ∃ ha : IsPlainSplit a, c = unionComponent ha c.2.1 := by
  have := subsingleton_pieceUnion (d := d) P
  obtain ⟨j, g⟩ := c
  have ha := IsPlainSplit.of_hom g (DefectPiece.isPlainSplit_plainSplit P _)
  refine ⟨ha, ?_⟩
  have key : ∀ (j' : Fin (pieceUnion d P).card) (g' : a ⟶ (pieceUnion d P).atom j'),
      j = j' → g.1 = g'.1 → (⟨j, g⟩ : Σ j, (a ⟶ (pieceUnion d P).atom j)) = ⟨j', g'⟩ := by
    rintro _ g' rfl h
    exact congrArg (Sigma.mk j) (Subtype.ext h)
  exact key _ _ (Subsingleton.elim _ _) rfl

/-- The points of a piece, as points of its union. -/
theorem mapPts_eq_mapPts_iff {a b : DefectUnion d n} {P : Piece n}
    (F : FormalUnion.Data a (pieceUnion d P)) (G : FormalUnion.Data b (pieceUnion d P))
    (p : a.Pts) (q : b.Pts) :
    FormalUnion.mapPts F p = FormalUnion.mapPts G q ↔
      (F p.1).2.1.map p.2 = (G q.1).2.1.map q.2 := by
  have := subsingleton_pieceUnion (d := d) P
  refine ⟨fun h => ?_, fun h => ?_⟩
  · let pr : (pieceUnion d P).Pts → P.pts := fun z => z.2
    exact congrArg pr h
  have key : ∀ (j : Fin (pieceUnion d P).card) (x : P.pts) (j' : Fin (pieceUnion d P).card)
      (x' : P.pts), x = x' → (⟨j, x⟩ : (pieceUnion d P).Pts) = ⟨j', x'⟩ := by
    intro j x j' x' e
    obtain rfl : j = j' := Subsingleton.elim _ _
    rw [e]
  exact key _ _ _ _ h

/-- An embedding of pieces as a morphism of their unions. -/
def pieceHom {P Q : Piece n} (e : Emb1 P Q) : pieceUnion d P ⟶ pieceUnion d Q :=
  ⟨fun _ => unionComponent (DefectPiece.isPlainSplit_plainSplit P _) e, fun p q h => by
    have := subsingleton_pieceUnion (d := d) P
    obtain ⟨i, x⟩ := p
    obtain ⟨i', x'⟩ := q
    obtain rfl : i = i' := Subsingleton.elim _ _
    exact congrArg (Sigma.mk i) (e.injective_map ((mapPts_eq_mapPts_iff _ _ _ _).1 h))⟩

variable (d n) in
/-- **Pieces as formal unions.** -/
def pieceUnions : EmbClass.Obj.{1} (EmbClass.all n) ⥤ DefectUnion d n where
  obj a := pieceUnion d a.down.1
  map f := pieceHom f.1
  map_id a := by
    refine Subtype.ext (funext fun i => ?_)
    exact (eq_unionComponent (a := (pieceUnion d a.down.1).atom i)
      ((𝟙 (pieceUnion d a.down.1) : pieceUnion d a.down.1 ⟶ pieceUnion d a.down.1).1 i)).2.symm
  map_comp f g := Subtype.ext (funext fun _ => rfl)

/-- Embeddings give morphisms continuously. -/
theorem continuous_unionComponent {a : DefectPiece d n} {P : Piece n} (ha : IsPlainSplit a) :
    Continuous fun e : Emb1 a.piece P => unionComponent ha e := by
  refine continuous_iff_continuousAt.2 fun e₀ => ?_
  let j₀ := pieceIndex (d := d) P (a.nonempty.map e₀.map)
  let T : Fin (pieceUnion d P).card → Type := fun j => a ⟶ (pieceUnion d P).atom j
  let mk₀ : T j₀ → Σ j, T j := fun g => ⟨j₀, g⟩
  have hmk : Continuous mk₀ := continuous_sigmaMk
  exact (hmk.comp (Continuous.subtype_mk continuous_id fun e =>
    ha.isAdmissible (DefectPiece.isPlainSplit_plainSplit P _) e)).continuousAt

/-- The functor is continuous. -/
theorem continuous_pieceHom (P Q : Piece n) :
    Continuous fun e : Emb1 P Q => pieceHom (d := d) e :=
  Continuous.subtype_mk (continuous_pi fun i => continuous_unionComponent (a := (pieceUnion d P).atom i)
    (P := Q) (DefectPiece.isPlainSplit_plainSplit P _)) _

/-! ### Merging parts -/

variable {S : DefectUnion d n} {P : Piece n} (hS : DefectUnion.All IsPlainSplit S)
  {e : ∀ c, Emb1 (S.atom c).piece P} (he : Emb1.IsUnion e)

/-- Plain split parts merged into their union. -/
def mergeParts : S ⟶ pieceUnion d P :=
  ⟨fun c => unionComponent (hS c) (e c), fun p q h => by
    have h' := he.bijective_sigma.1 (a₁ := ⟨p.1, p.2⟩) (a₂ := ⟨q.1, q.2⟩)
      ((mapPts_eq_mapPts_iff _ _ p q).1 h)
    exact h'⟩

variable {T : DefectUnion d n}

/-- The embedding of a piece of `T` in `P` given by a morphism. -/
abbrev atomEmb (g : T ⟶ pieceUnion d P) (t : Fin T.card) : Emb1 (T.atom t).piece P :=
  (g.1 t).2.1

/-- A connected piece lands in one part. -/
theorem exists_part_eq [∀ t, PreconnectedSpace (T.atom t).piece.pts] (g : T ⟶ pieceUnion d P)
    (t : Fin T.card) :
    range (atomEmb g t).map ⊆ range
      (e (he.homeomorph.symm ((atomEmb g t).map (T.atom t).nonempty.some)).1).map := by
  have := (T.atom t).nonempty
  obtain ⟨c, hc⟩ := he.exists_range_subset (fun _ : PUnit.{1} => atomEmb g t) continuous_const
  obtain ⟨p, hp⟩ := hc PUnit.unit ⟨(T.atom t).nonempty.some, rfl⟩
  rw [← hp, he.homeomorph_symm_map]
  exact hc PUnit.unit

/-- A morphism composed with the merging, at a piece. -/
theorem atomEmb_comp_mergeParts (f : T ⟶ S) (t : Fin T.card) :
    atomEmb (f ≫ mergeParts hS he) t = (e (f.1 t).1).comp (f.1 t).2.1 :=
  rfl

include hS in
/-- **Composition with the merging of parts is a homeomorphism out of unions of connected
pieces.** -/
theorem isHomeomorph_comp_mergeParts [∀ t, PreconnectedSpace (T.atom t).piece.pts] :
    IsHomeomorph fun f : T ⟶ S => f ≫ mergeParts hS he := by
  let idx : (T ⟶ pieceUnion d P) → Fin T.card → Fin S.card := fun g t =>
    (he.homeomorph.symm ((atomEmb g t).map (T.atom t).nonempty.some)).1
  have hr := fun g t => exists_part_eq he (T := T) g t
  have hT : ∀ g : T ⟶ pieceUnion d P, DefectUnion.All IsPlainSplit T := fun g t =>
    (eq_unionComponent (g.1 t)).1
  let L : ∀ g t, Emb1 (T.atom t).piece (S.atom (idx g t)).piece := fun g t =>
    Emb1.lift (he.hasSmoothInverse _) (atomEmb g t) (hr g t)
  let F : ∀ g, FormalUnion.Data T S := fun g t =>
    ⟨idx g t, ⟨L g t, (hT g t).isAdmissible (hS _) _⟩⟩
  have hF : ∀ g (p : T.Pts), (e (F g p.1).1).map ((L g p.1).map p.2) = (atomEmb g p.1).map p.2 :=
    fun g p => Emb1.map_liftMap _ _ (hr g p.1) p.2
  let inv : (T ⟶ pieceUnion d P) → (T ⟶ S) := fun g => ⟨F g, fun p q h => g.2 <| by
    refine (mapPts_eq_mapPts_iff _ _ p q).2 ?_
    rw [← hF g p, ← hF g q]
    exact congrArg (fun z : S.Pts => (e z.1).map z.2) h⟩
  have hval : ∀ g, inv g ≫ mergeParts hS he = g := fun g => Subtype.ext (funext fun t => by
    obtain ⟨ha, hc⟩ := eq_unionComponent (g.1 t)
    rw [hc]
    obtain ⟨_, hc'⟩ := eq_unionComponent ((inv g ≫ mergeParts hS he).1 t)
    rw [hc']
    exact congrArg (unionComponent ha) (Emb1.comp_lift (he.hasSmoothInverse _) _ (hr g t)))
  have hinj : Function.Injective fun f : T ⟶ S => f ≫ mergeParts hS he := fun f f' h =>
    Subtype.ext (funext fun t => by
      have h' := congrArg (fun g => atomEmb g t) h
      simp only [atomEmb_comp_mergeParts] at h'
      have key : ∀ x y : Σ c : Fin S.card, (T.atom t ⟶ S.atom c),
          (e x.1).comp x.2.1 = (e y.1).comp y.2.1 → x = y := by
        rintro ⟨c, u⟩ ⟨c', u'⟩ h'
        obtain rfl : c = c' := congrArg Sigma.fst (he.bijective_sigma.1
          (a₁ := ⟨c, u.1.map (T.atom t).nonempty.some⟩) (a₂ := ⟨c', u'.1.map _⟩)
          (DFunLike.congr_fun (congrArg Emb1.map h') _))
        exact congrArg (Sigma.mk c) (Subtype.ext (Emb1.comp_left_injective _ h'))
      exact key _ _ h')
  have hem : ∀ t, Continuous fun g : T ⟶ pieceUnion d P => atomEmb g t := fun t => by
    let Y : Fin (pieceUnion d P).card → Type := fun j => T.atom t ⟶ (pieceUnion d P).atom j
    let v : (Σ j, Y j) → Emb1 (T.atom t).piece P := fun z => z.2.1
    have hv : Continuous v := continuous_sigma fun _ => continuous_subtype_val
    exact hv.comp ((continuous_apply t).comp continuous_subtype_val)
  have hidx : ∀ t, IsLocallyConstant fun g : T ⟶ pieceUnion d P => idx g t := fun t => by
    refine (IsLocallyConstant.iff_continuous _).2 ?_
    exact (continuous_sigma fun _ => continuous_const).comp (he.homeomorph.symm.continuous.comp
      ((continuous_eval_const _).comp ((Emb1.continuous_map _ _).comp (hem t))))
  have hcinv : Continuous inv := by
    refine Continuous.subtype_mk (continuous_pi fun t => continuous_iff_continuousAt.2 fun g₀ => ?_) _
    let U : Set (T ⟶ pieceUnion d P) := {g | idx g t = idx g₀ t}
    have hU : IsOpen U := (hidx t).isOpen_fiber _
    refine ContinuousOn.continuousAt ?_ (hU.mem_nhds rfl)
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    let Z : Fin S.card → Type := fun c => T.atom t ⟶ S.atom c
    let mk₀ : Z (idx g₀ t) → Σ c, Z c := fun u => ⟨idx g₀ t, u⟩
    have hr₀ : ∀ g : U, range (atomEmb g.1 t).map ⊆ range (e (idx g₀ t)).map := fun g =>
      g.2 ▸ hr g.1 t
    have hmk : Continuous mk₀ := continuous_sigmaMk
    refine (hmk.comp (Continuous.subtype_mk (Emb1.continuous_lift (he.hasSmoothInverse (idx g₀ t))
      (fun g : U => atomEmb g.1 t) ((hem t).comp continuous_subtype_val) hr₀) fun g =>
        (hT g.1 t).isAdmissible (hS _) _)).congr fun g => ?_
    have key : ∀ (c : Fin S.card) (hc : c = idx g₀ t) (hrc : range (atomEmb g.1 t).map ⊆
        range (e c).map),
        mk₀ ⟨Emb1.lift (he.hasSmoothInverse (idx g₀ t)) (atomEmb g.1 t) (hr₀ g),
          (hT g.1 t).isAdmissible (hS _) _⟩ =
          (⟨c, ⟨Emb1.lift (he.hasSmoothInverse c) (atomEmb g.1 t) hrc,
            (hT g.1 t).isAdmissible (hS c) _⟩⟩ : Σ c, Z c) := by
      rintro _ rfl _
      rfl
    exact key _ g.2 (hr g.1 t)
  exact isHomeomorph_iff_exists_inverse.2 ⟨(FormalUnion.continuous_comp
    DefectPiece.continuous_comp _ _ _).comp (continuous_id.prodMk continuous_const),
    inv, fun f => hinj (hval _), hval, hcinv⟩

end FieldTheoryResults.DefectTriple

end
