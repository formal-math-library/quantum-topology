/-
Rules of surgery from values of standard pieces.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Rules.Translate
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.Rules

/-!
# Rules of surgery from standard pieces

Let every closed surface be diffeomorphic to one of a family of standard surfaces, let the
diffeomorphisms between standard surfaces have values which compose, and let every elementary
piece be a translate of one of a family of standard pieces with given values, these values being
natural for the translations between standard pieces.  Then every surface, diffeomorphism and
piece gets a value, through any identification with standard ones, and the values are natural.
They are rules of surgery once exchange and cancellation hold for them.

## Main definitions

* `BordismPresentation.Surgery.StandardPieces D Z`: the standard values.
* `StandardPieces.objOf`, `StandardPieces.mapOf`, `StandardPieces.el`: the values they give.
* `StandardPieces.toRules`: the rules.

## Main results

* `StandardPieces.natural_el`: naturality.
* `StandardPieces.mapOf_standard`, `StandardPieces.el_standard`: the standard values are kept.
-/

open scoped Manifold ContDiff
open CategoryTheory BordismB

noncomputable section

namespace BordismPresentation.Surgery

universe w v u

variable (D : Type u) [Category.{v} D] {ι : Type w} (Z : ι → ClosedOrientedManifold 2)

/-- Values in `D` for standard surfaces, for the classes of diffeomorphisms between them and for
standard pieces, such that every surface is diffeomorphic to a standard one, every piece is a
translate of a standard one and the values are natural for translations of standard pieces. -/
structure StandardPieces where
  /-- The value of a standard surface. -/
  obj : ι → D
  /-- The value of the class of a diffeomorphism between standard surfaces. -/
  map : ∀ {i j : ι} (x : Z i ⟶ Z j), Generation.diffeoClasses 2 x → (obj i ⟶ obj j)
  /-- Identities go to identities. -/
  map_id : ∀ i, map (𝟙 (Z i)) ((Generation.diffeoClasses 2).id_mem _) = 𝟙 (obj i)
  /-- The values of diffeomorphisms compose. -/
  map_comp : ∀ {i j k : ι} {x : Z i ⟶ Z j} {y : Z j ⟶ Z k}
    (hx : Generation.diffeoClasses 2 x) (hy : Generation.diffeoClasses 2 y),
    map (x ≫ y) ((Generation.diffeoClasses 2).comp_mem x y hx hy) = map x hx ≫ map y hy
  /-- The standard pieces. -/
  Cell : Type w
  /-- The incoming standard surface of a standard piece. -/
  src : Cell → ι
  /-- The outgoing standard surface of a standard piece. -/
  tgt : Cell → ι
  /-- The class of a standard piece. -/
  cls : ∀ c, Z (src c) ⟶ Z (tgt c)
  /-- Its structure of a piece. -/
  piece : ∀ c, Piece (cls c)
  /-- Its value. -/
  cell : ∀ c, obj (src c) ⟶ obj (tgt c)
  /-- Every closed surface is diffeomorphic to a standard one. -/
  cover : ∀ L : ClosedOrientedManifold 2, ∃ (i : ι)
    (f : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (Z i).carrier), L.orientation.Preserves (Z i).orientation f
  /-- Every piece is a translate of a standard one. -/
  exists_translate : ∀ {L M : ClosedOrientedManifold 2} {x : L ⟶ M} (p : Piece x), ∃ (c : Cell)
    (f : (Z (src c)).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier)
    (hf : (Z (src c)).orientation.Preserves L.orientation f)
    (g : (Z (tgt c)).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M.carrier)
    (hg : (Z (tgt c)).orientation.Preserves M.orientation g),
    (piece c).IsTranslate f hf g hg p
  /-- The values are natural for translations of standard pieces. -/
  natural : ∀ {c c' : Cell} (f : (Z (src c)).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (Z (src c')).carrier)
    (hf : (Z (src c)).orientation.Preserves (Z (src c')).orientation f)
    (g : (Z (tgt c)).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (Z (tgt c')).carrier)
    (hg : (Z (tgt c)).orientation.Preserves (Z (tgt c')).orientation g),
    (piece c).IsTranslate f hf g hg (piece c') →
    cell c ≫ map _ (Generation.diffeoClasses.ofDiffeo g hg) =
      map _ (Generation.diffeoClasses.ofDiffeo f hf) ≫ cell c'

namespace StandardPieces

variable {D Z} (S : StandardPieces D Z) {i j k : ι} {L M L' M' : ClosedOrientedManifold 2}

/-- The value of a diffeomorphism between standard surfaces. -/
def mapD (f : (Z i).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (Z j).carrier)
    (hf : (Z i).orientation.Preserves (Z j).orientation f) : S.obj i ⟶ S.obj j :=
  S.map _ (Generation.diffeoClasses.ofDiffeo f hf)

/-- The value depends only on the class. -/
theorem map_congr {x y : Z i ⟶ Z j} (h : x = y) (hx : Generation.diffeoClasses 2 x)
    (hy : Generation.diffeoClasses 2 y) : S.map x hx = S.map y hy := by
  subst h
  rfl

/-- Composites of diffeomorphisms. -/
theorem mapD_trans (f : (Z i).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (Z j).carrier) (hf)
    (g : (Z j).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (Z k).carrier) (hg) :
    S.mapD f hf ≫ S.mapD g hg = S.mapD (f.trans g) (preserves_trans hf hg) :=
  (S.map_comp _ _).symm.trans (S.map_congr (ofDiffeo_comp f hf g hg) _ _)

/-- Equal diffeomorphisms have equal values. -/
theorem mapD_congr {f g : (Z i).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (Z j).carrier} (h : ∀ x, f x = g x) (hf)
    (hg) : S.mapD f hf = S.mapD g hg := by
  obtain rfl : f = g := Diffeomorph.ext h
  rfl

/-- The value of the identity. -/
theorem mapD_refl (f : (Z i).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (Z i).carrier) (hf) (h : ∀ x, f x = x) :
    S.mapD f hf = 𝟙 _ := by
  obtain rfl : f = Diffeomorph.refl (𝓡 2) (Z i).carrier ∞ := Diffeomorph.ext h
  exact S.map_id i

/-- The standard surface chosen for a closed surface. -/
def indexOf (L : ClosedOrientedManifold 2) : ι :=
  (S.cover L).choose

/-- The chosen identification with it. -/
def coord (L : ClosedOrientedManifold 2) :
    L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (Z (S.indexOf L)).carrier :=
  (S.cover L).choose_spec.choose

/-- It preserves orientation. -/
theorem preserves_coord (L : ClosedOrientedManifold 2) :
    L.orientation.Preserves (Z (S.indexOf L)).orientation (S.coord L) :=
  (S.cover L).choose_spec.choose_spec

/-- The value of a closed surface. -/
abbrev objOf (L : ClosedOrientedManifold 2) : D :=
  S.obj (S.indexOf L)

/-- The class of a morphism between the chosen standard surfaces. -/
def transport (x : L ⟶ M) : Z (S.indexOf L) ⟶ Z (S.indexOf M) :=
  (ClosedOrientedManifold.isoOfDiffeo (S.coord L) (S.preserves_coord L)).inv ≫ x ≫
    (ClosedOrientedManifold.isoOfDiffeo (S.coord M) (S.preserves_coord M)).hom

/-- A transported class of a diffeomorphism is one. -/
theorem diffeoClasses_transport {x : L ⟶ M} (hx : Generation.diffeoClasses 2 x) :
    Generation.diffeoClasses 2 (S.transport x) :=
  (Generation.diffeoClasses 2).comp_mem _ _ (Generation.diffeoClasses.ofDiffeo _ _)
    ((Generation.diffeoClasses 2).comp_mem _ _ hx (Generation.diffeoClasses.ofDiffeo _ _))

/-- The value of the class of a diffeomorphism. -/
def mapOf (x : L ⟶ M) (hx : Generation.diffeoClasses 2 x) : S.objOf L ⟶ S.objOf M :=
  S.map (S.transport x) (S.diffeoClasses_transport hx)

/-- Identities go to identities. -/
theorem mapOf_id (L : ClosedOrientedManifold 2) :
    S.mapOf (𝟙 L) ((Generation.diffeoClasses 2).id_mem L) = 𝟙 (S.objOf L) :=
  (S.map_congr (by simp [transport]) _ _).trans (S.map_id _)

/-- The values of diffeomorphisms compose. -/
theorem mapOf_comp {N : ClosedOrientedManifold 2} {x : L ⟶ M} {y : M ⟶ N}
    (hx : Generation.diffeoClasses 2 x) (hy : Generation.diffeoClasses 2 y) :
    S.mapOf (x ≫ y) ((Generation.diffeoClasses 2).comp_mem x y hx hy) =
      S.mapOf x hx ≫ S.mapOf y hy :=
  (S.map_congr (by simp [transport]) _ _).trans (S.map_comp _ _)

/-- The value of a diffeomorphism read in the chosen standard surfaces. -/
theorem mapOf_ofDiffeo (f : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M.carrier) (hf) :
    S.mapOf _ (Generation.diffeoClasses.ofDiffeo f hf) =
      S.mapD (((S.coord L).symm.trans f).trans (S.coord M))
        (preserves_trans (preserves_trans (preserves_symm _ (S.preserves_coord L)) hf)
          (S.preserves_coord M)) := by
  refine S.map_congr ?_ _ _
  simp only [transport, ClosedOrientedManifold.isoOfDiffeo]
  rw [← Category.assoc, ofDiffeo_comp, ofDiffeo_comp]

/-- The value which a translation from a standard piece gives to a piece. -/
def valueVia (c : S.Cell) (f : (Z (S.src c)).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier)
    (hf : (Z (S.src c)).orientation.Preserves L.orientation f)
    (g : (Z (S.tgt c)).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M.carrier)
    (hg : (Z (S.tgt c)).orientation.Preserves M.orientation g) : S.objOf L ⟶ S.objOf M :=
  S.mapD (f.trans (S.coord L)).symm (preserves_symm _ (preserves_trans hf (S.preserves_coord L))) ≫
    S.cell c ≫ S.mapD (g.trans (S.coord M)) (preserves_trans hg (S.preserves_coord M))

/-- The value of a piece. -/
def el {x : L ⟶ M} (p : Piece x) : S.objOf L ⟶ S.objOf M :=
  S.valueVia _ _ (S.exists_translate p).choose_spec.choose_spec.choose _
    (S.exists_translate p).choose_spec.choose_spec.choose_spec.choose_spec.choose

/-- **The value of a piece does not depend on the translation.** -/
theorem el_eq_valueVia {x : L ⟶ M} {p : Piece x} {c : S.Cell}
    {f : (Z (S.src c)).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier}
    {hf : (Z (S.src c)).orientation.Preserves L.orientation f}
    {g : (Z (S.tgt c)).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M.carrier}
    {hg : (Z (S.tgt c)).orientation.Preserves M.orientation g}
    (h : (S.piece c).IsTranslate f hf g hg p) : S.el p = S.valueVia c f hf g hg := by
  obtain ⟨c', f', hf', g', hg', h', he⟩ : ∃ c' f' hf' g' hg',
      (S.piece c').IsTranslate f' hf' g' hg' p ∧ S.el p = S.valueVia c' f' hf' g' hg' :=
    ⟨_, _, _, _, _,
      (S.exists_translate p).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec, rfl⟩
  rw [he]
  have hn : S.cell c' ≫ S.mapD (g'.trans g.symm) _ = S.mapD (f'.trans f.symm) _ ≫ S.cell c :=
    S.natural _ _ _ _ (h'.trans h.symm)
  have hg'' : S.mapD (g'.trans (S.coord M)) (preserves_trans hg' (S.preserves_coord M)) =
      S.mapD (g'.trans g.symm) (preserves_trans hg' (preserves_symm g hg)) ≫
        S.mapD (g.trans (S.coord M)) (preserves_trans hg (S.preserves_coord M)) :=
    (S.mapD_congr (fun z => by simp) _ _).trans (S.mapD_trans _ _ _ _).symm
  rw [valueVia, valueVia, hg'', ← Category.assoc (S.cell c'), hn, Category.assoc,
    ← Category.assoc, S.mapD_trans]
  congr 1
  exact S.mapD_congr (fun z => by simp) _ _

/-- **Naturality.** -/
theorem natural_el {x : L ⟶ M} {x' : L' ⟶ M'}
    (f : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L'.carrier) (hf : L.orientation.Preserves L'.orientation f)
    (g : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M'.carrier) (hg : M.orientation.Preserves M'.orientation g)
    {p : Piece x} {q : Piece x'} (h : p.IsTranslate f hf g hg q) :
    S.el p ≫ S.mapOf _ (Generation.diffeoClasses.ofDiffeo g hg) =
      S.mapOf _ (Generation.diffeoClasses.ofDiffeo f hf) ≫ S.el q := by
  obtain ⟨c, a, ha, b, hb, hp⟩ := S.exists_translate p
  rw [S.el_eq_valueVia hp, S.el_eq_valueVia (hp.trans h), S.mapOf_ofDiffeo, S.mapOf_ofDiffeo,
    valueVia, valueVia, Category.assoc, Category.assoc, S.mapD_trans, ← Category.assoc (S.mapD _ _)
      (S.mapD _ _), S.mapD_trans]
  congr 1
  · exact S.mapD_congr (fun z => by simp) _ _
  · exact congrArg _ (S.mapD_congr (fun z => by simp) _ _)

/-- **Rules of surgery from standard pieces**, given exchange and cancellation. -/
def toRules
    (hexchange : ∀ {L M M' N : ClosedOrientedManifold 2} {x : L ⟶ M} {y : M ⟶ N} {x' : L ⟶ M'}
      {y' : M' ⟶ N} (p : Piece x) (q : Piece y) (q' : Piece x') (p' : Piece y'),
      x ≫ y = x' ≫ y' → p.index = p'.index → q.index = q'.index →
      Carried y p.outCircle p'.outCircle → Carried y' q'.outCircle q.outCircle →
      Carried x q'.inCircle q.inCircle → Carried x' p.inCircle p'.inCircle →
      Apart p.outCircle q.inCircle → Apart q'.outCircle p'.inCircle →
      Apart p'.outCircle q.outCircle → Apart p.inCircle q'.inCircle →
      S.el p ≫ S.el q = S.el q' ≫ S.el p')
    (hcancel : ∀ {L M N : ClosedOrientedManifold 2} {x : L ⟶ M} {y : M ⟶ N} (p : Piece x)
      (q : Piece y) (hxy : Generation.diffeoClasses 2 (x ≫ y)),
      q.index = p.index + 1 → CrossesOnce p.outCircle q.inCircle →
      S.el p ≫ S.el q = S.mapOf _ hxy) : Rules D where
  obj := S.objOf
  map := S.mapOf
  el := S.el
  map_id := S.mapOf_id
  map_comp := S.mapOf_comp
  natural f hf g hg _ _ h₁ h₂ h₃ h₄ := S.natural_el f hf g hg ⟨h₁, h₂, h₃, h₄⟩
  exchange := hexchange
  cancel := hcancel

/-- The identification of the value of a standard surface. -/
def standardIso (i : ι) : S.objOf (Z i) ≅ S.obj i where
  hom := S.mapD (S.coord (Z i)).symm (preserves_symm _ (S.preserves_coord _))
  inv := S.mapD (S.coord (Z i)) (S.preserves_coord _)
  hom_inv_id := (S.mapD_trans _ _ _ _).trans (S.mapD_refl _ _ fun z => by simp)
  inv_hom_id := (S.mapD_trans _ _ _ _).trans (S.mapD_refl _ _ fun z => by simp)

/-- The value of a standard diffeomorphism is the given one. -/
theorem mapOf_standard (x : Z i ⟶ Z j) (hx : Generation.diffeoClasses 2 x) :
    (S.standardIso i).inv ≫ S.mapOf x hx ≫ (S.standardIso j).hom = S.map x hx := by
  obtain ⟨f, hf, rfl⟩ := hx
  show S.mapD _ _ ≫ _ ≫ S.mapD _ _ = S.mapD f hf
  rw [show S.mapOf (Hom.ofDiffeo f hf : Z i ⟶ Z j) _ = _ from S.mapOf_ofDiffeo f hf,
    S.mapD_trans, S.mapD_trans]
  exact S.mapD_congr (fun z => by simp) _ _

/-- The value of a standard piece is the given one. -/
theorem el_standard (c : S.Cell) :
    (S.standardIso (S.src c)).inv ≫ S.el (S.piece c) ≫ (S.standardIso (S.tgt c)).hom =
      S.cell c := by
  rw [S.el_eq_valueVia (Piece.IsTranslate.refl _), valueVia]
  show S.mapD _ _ ≫ (_ ≫ _ ≫ S.mapD _ _) ≫ S.mapD _ _ = _
  rw [Category.assoc, Category.assoc, S.mapD_trans, ← Category.assoc (S.mapD _ _) (S.mapD _ _),
    S.mapD_trans, S.mapD_refl _ _ fun z => by simp, S.mapD_refl _ _ fun z => by simp,
    Category.comp_id, Category.id_comp]

end StandardPieces

end BordismPresentation.Surgery
