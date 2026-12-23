import Canon.AlgebraicTopology.TQFT.ModularFunctor.Reconstruction
import Canon.Lemmas.ComplementaryLemmas.ModularFunctor.TypeFMove
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Spectral.Prespectral
import Mathlib.Data.SetLike.Fintype
import Canon.Models.Given_e971caa3

open Set ExtendedSurface ModularFunctor.LabelSet

noncomputable section

namespace ModularFunctor

variable {L : Type} [ModularFunctor.LabelSet L] {S : ∀ t : Fin 3, StandardSurface ((t : ℕ) + 1)}

/-- `(id, k) : W → W`, the identity mapping class with framing `k`. -/
def framedId (W : LabeledExtendedSurface L) (k : ℤ) : W.Hom W :=
  ⟨⟨Quot.mk _ (Homeo.refl _), k⟩, Homeo.refl _, rfl, fun i => ⟨i, fun _ => rfl, rfl⟩⟩

/-- The PL circle has a point (the vertex `e₀` of `∂Δ²`). -/
theorem Reconstruction.nonempty_stdPLCircle : Nonempty stdPLCircle := by
  refine ⟨⟨Finsupp.single 0 1, ?_⟩⟩
  rw [Geometry.SimplicialComplex.mem_space_iff]
  refine ⟨{Finsupp.single 0 1}, ?_, subset_convexHull ℝ _ (by simp)⟩
  simp [Geometry.SimplicialComplex.stdSimplexBoundary, Geometry.SimplicialComplex.onFinsupp,
    Geometry.SimplicialComplex.ofAffineIndependent, PreAbstractSimplicialComplex.map]
  refine ⟨{0}, ?_, by simp⟩
  simp [Finset.eq_univ_iff_forall]
  exact ⟨1, by decide⟩

/-- `Q_000` is the empty surface.
Catalogue: qt-def-the-standard-surface-q-ijk. -/
theorem QSurface.isEmpty_carrier_zero (Q : QSurface S 0) : IsEmpty Q.carrier :=
  ⟨fun x => (Q.split x).1.2.elim0⟩

/-- `Q_n` has a point as soon as it has a component. -/
theorem QSurface.nonempty_carrier {n : Fin 3 → ℕ} (Q : QSurface S n) {t : Fin 3} (ht : 0 < n t) :
    Nonempty Q.carrier := by
  obtain ⟨s⟩ := Reconstruction.nonempty_stdPLCircle
  exact ⟨Q.split.symm ⟨⟨t, ⟨0, ht⟩⟩, (S t).param ((S t).numbering 0) s⟩⟩

/-- Circles of distinct components, or distinct circles of one component, are distinct. -/
theorem QSurface.pieceCircle_inj {n : Fin 3 → ℕ} (Q : QSurface S n) {c c' : QIndex n}
    {j : Fin (c.1 + 1)} {j' : Fin (c'.1 + 1)} (h : Q.pieceCircle c j = Q.pieceCircle c' j') :
    c = c' ∧ HEq j j' := by
  obtain ⟨rfl, hj⟩ := Sigma.mk.inj_iff.1 (Q.circle.injective h)
  exact ⟨rfl, heq_of_eq ((S c.1).numbering.injective (eq_of_heq hj))⟩

/-- A surface presented as a gluing of `Q_n` is empty only for `n = 0`. -/
theorem QGluing.eq_zero_of_isEmpty {n : Fin 3 → ℕ} {Q : QSurface S n} {W : ExtendedSurface}
    (p : QGluing Q W) (hW : IsEmpty W.carrier) : n = 0 := by
  funext t
  by_contra ht
  obtain ⟨x⟩ := Q.nonempty_carrier (Nat.pos_of_ne_zero ht)
  exact hW.elim (p.equiv.symm (Q.gluingMap p.perm x))

/-- An le-morphism `W → Y` into an empty `Y` has empty source. -/
theorem isEmpty_dom_of_hom {W Y : LabeledExtendedSurface L}
    (g : W.Hom Y) (hY : IsEmpty Y.toExtendedSurface.carrier) :
    IsEmpty W.toExtendedSurface.carrier := by
  obtain ⟨h, -, -⟩ := g.exists_preservesLabels
  exact ⟨fun x => hY.elim (h.toHomeomorph x)⟩

/-- An le-morphism `W → Y` from an empty `W` has empty target. -/
theorem isEmpty_cod_of_hom {W Y : LabeledExtendedSurface L}
    (g : W.Hom Y) (hW : IsEmpty W.toExtendedSurface.carrier) :
    IsEmpty Y.toExtendedSurface.carrier := by
  obtain ⟨h, -, -⟩ := g.exists_preservesLabels
  exact ⟨fun y => hW.elim (h.toHomeomorph.symm y)⟩

/-- `Q_ijk` has `i + 2j + 3k` boundary circles (one per disk, two per annulus, three per pants).
Catalogue: qt-def-the-standard-surface-q-ijk. -/
theorem QSurface.card_boundaryIndex {n : Fin 3 → ℕ} (Q : QSurface S n) :
    Nat.card Q.boundaryIndex = n 0 + 2 * n 1 + 3 * n 2 := by
  have e : Q.boundaryIndex ≃ Σ t : Fin 3, Fin (n t) × Fin ((t : ℕ) + 1) :=
    Q.circle.symm.trans <|
      (Equiv.sigmaCongrRight fun c : QIndex n => (S c.1).numbering.symm).trans <|
      (Equiv.sigmaAssoc fun t (_ : Fin (n t)) => Fin ((t : ℕ) + 1)).trans <|
        Equiv.sigmaCongrRight fun t => Equiv.sigmaEquivProd _ _
  rw [Nat.card_congr e, Nat.card_sigma, Fin.sum_univ_three]
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fin.val_zero,
    Fin.val_one, Fin.val_two]
  ring

/-- Circle `b` of the piece `c` is, through `split`, the circle `circle ⟨c, b⟩` of `Q_ijk`.
Catalogue: qt-def-the-standard-surface-q-ijk. -/
theorem QSurface.split_param {n : Fin 3 → ℕ} (Q : QSurface S n) (c : QIndex n)
    (b : (S c.1).boundaryIndex) (t : stdPLCircle) :
    Q.split (Q.param (Q.circle ⟨c, b⟩) t) = ⟨c, (S c.1).param b t⟩ :=
  Q.isSigmaUnionVia.1 c b t

namespace Reconstruction

variable (Q : QFamily S) (Y : LabeledExtendedSurface L)

/-- Every gluing datum `(τ, l)` on `Q_n`, whatever its labels `l`, lies in `W_n` of its own
le-surface (via `id`).
Catalogue: qt-def-the-set-w-ijk-of-le-surfaces-le-morphic-to-y. -/
theorem mem_gluingSet_self {n : Fin 3 → ℕ} (d : GluingDatum L Q n) :
    d ∈ gluingSet Q d.surface n :=
  ⟨framedId _ 0⟩

/-- Degenerate case: `W_000(Y)` is nonempty only for empty `Y` (`(Q_000)_τ` is empty).
Catalogue: qt-def-the-set-w-ijk-of-le-surfaces-le-morphic-to-y. -/
theorem isEmpty_of_mem_gluingSet_zero {d : GluingDatum L Q 0} (hd : d ∈ gluingSet Q Y 0) :
    IsEmpty Y.toExtendedSurface.carrier := by
  have : IsEmpty (Q 0).carrier := QSurface.isEmpty_carrier_zero _
  have hW : IsEmpty d.surface.toExtendedSurface.carrier :=
    ⟨fun x => Quot.ind (β := fun _ => False) (fun y => isEmptyElim y) (d.presentation.equiv x)⟩
  obtain ⟨g⟩ := hd
  exact isEmpty_cod_of_hom g hW

/-- `W_n ⊆ 𝒲` for every `n`, including `n = 0` (the empty gluing).
Catalogue: qt-def-the-set-of-all-q-ijk-type-gluings-le-morphic-to-y. -/
theorem gluingSet_subset_gluingUnion (n : Fin 3 → ℕ) :
    Sigma.mk n '' gluingSet Q Y n ⊆ gluingUnion Q Y :=
  subset_iUnion (fun n => Sigma.mk n '' gluingSet Q Y n) n

/-- `(n, d) ∈ 𝒲` iff `d ∈ W_n` (the union is disjoint over `n`), `n = 0` included.
Catalogue: qt-def-the-set-of-all-q-ijk-type-gluings-le-morphic-to-y. -/
theorem mem_gluingUnion_iff {n : Fin 3 → ℕ} {d : GluingDatum L Q n} :
    (⟨n, d⟩ : Σ n, GluingDatum L Q n) ∈ gluingUnion Q Y ↔ d ∈ gluingSet Q Y n := by
  refine ⟨fun h => ?_, fun h => gluingSet_subset_gluingUnion Q Y n ⟨d, h, rfl⟩⟩
  obtain ⟨m, ⟨d', hd', he⟩⟩ := mem_iUnion.1 h
  obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.1 he
  exact eq_of_heq he ▸ hd'

/-- A surface presented as a gluing of `Q_n` (any labels) is in `𝒲` of itself.
Catalogue: qt-def-the-set-of-all-q-ijk-type-gluings-le-morphic-to-y. -/
theorem mk_mem_gluingUnion_self {n : Fin 3 → ℕ} (d : GluingDatum L Q n) :
    (⟨n, d⟩ : Σ n, GluingDatum L Q n) ∈ gluingUnion Q d.surface :=
  (mem_gluingUnion_iff Q _).2 (mem_gluingSet_self Q d)

/-- Degenerate case: if `𝒲(Y)` contains data with empty le-surface, `Y` is empty.
Catalogue: qt-def-the-set-of-all-q-ijk-type-gluings-le-morphic-to-y. -/
theorem isEmpty_of_mem_gluingUnion {x : Σ n, GluingDatum L Q n} (hx : x ∈ gluingUnion Q Y)
    (hW : IsEmpty x.2.surface.toExtendedSurface.carrier) : IsEmpty Y.toExtendedSurface.carrier := by
  obtain ⟨n, d⟩ := x
  obtain ⟨g⟩ := (mem_gluingUnion_iff Q Y).1 hx
  exact isEmpty_cod_of_hom g hW

/-- Any gluing datum `d` on `Q_n` is (the datum of) a vertex of `Γ⁰` of its own le-surface.
Catalogue: qt-def-the-0-skeleton-0-of-1-y. -/
theorem Vertex.exists_datum_eq {n : Fin 3 → ℕ} (d : GluingDatum L Q n) :
    ∃ f : Vertex Q d.surface, f.datum = ⟨n, d⟩ :=
  ⟨⟨⟨n, d⟩, mk_mem_gluingUnion_self Q d, framedId _ 0⟩, rfl⟩

/-- `Γ⁰` carries the `ℤ` of framings: changing the framing of a vertex gives a vertex.
Catalogue: qt-def-the-0-skeleton-0-of-1-y. -/
theorem Vertex.exists_framing (f : Vertex Q Y) (k : ℤ) :
    ∃ f' : Vertex Q Y, f'.datum = f.datum ∧ f'.hom.toExtendedMorphism.framing = k :=
  ⟨⟨f.datum, f.mem, ⟨⟨f.hom.toExtendedMorphism.mappingClass, k⟩, f.hom.exists_preservesLabels⟩⟩,
    rfl, rfl⟩

/-- Degenerate case: for `Y` empty every vertex of `Γ⁰(Y)` is on `Q_000`.
Catalogue: qt-def-the-0-skeleton-0-of-1-y. -/
theorem Vertex.datum_fst_eq_zero (hY : IsEmpty Y.toExtendedSurface.carrier) (f : Vertex Q Y) :
    f.datum.1 = 0 :=
  f.presentation.eq_zero_of_isEmpty (isEmpty_dom_of_hom f.hom hY)

/-- A 1-cell from `f` to `f'` carries a move `g` with `f' ∘ g = f`.
Catalogue: qt-def-the-1-complex-1-y. -/
theorem Edge.comp_move {f f' : Vertex Q Y} (e : Edge Q Y f f') :
    f'.hom.toExtendedMorphism.comp e.move.toExtendedMorphism = f.hom.toExtendedMorphism :=
  e.comp_eq

/-- The move of a 1-cell lies in `E`, through the presentations carried by its two ends.
Catalogue: qt-def-the-1-complex-1-y. -/
theorem Edge.isElementary_move {f f' : Vertex Q Y} (e : Edge Q Y f f') :
    IsElementary Q f.presentation f'.presentation e.move :=
  e.isElementary

/-- The two ends of a 1-cell are on the same `Q_n` (types M, F, S), or the target has one more `A`
(type A), or one `A` less and one more `D` and `P` (type D).
Catalogue: qt-def-the-1-complex-1-y. -/
theorem Edge.counts {f f' : Vertex Q Y} (e : Edge Q Y f f') :
    f'.datum.1 = f.datum.1 ∨ f'.datum.1 = Function.update f.datum.1 1 (f.datum.1 1 + 1) ∨
      (f'.datum.1 0 = f.datum.1 0 + 1 ∧ f'.datum.1 1 + 1 = f.datum.1 1 ∧
        f'.datum.1 2 = f.datum.1 2 + 1) := by
  rcases e.isElementary with ⟨hn, -⟩ | ⟨hn, -⟩ | ⟨hn, -⟩ | hA | hD
  · exact .inl hn
  · exact .inl hn
  · exact .inl hn
  · exact .inr (.inl hA.1)
  · exact .inr (.inr hD.1)

/-- Degenerate case: for `Y` empty every 1-cell of `Γ¹(Y)` is of type M (both ends are on `Q_000`,
which has no `P`, `A` or component at all).
Catalogue: qt-def-the-1-complex-1-y. -/
theorem Edge.isTypeM_of_isEmpty (hY : IsEmpty Y.toExtendedSurface.carrier) {f f' : Vertex Q Y}
    (e : Edge Q Y f f') :
    ∃ hn : f'.datum.1 = f.datum.1, IsTypeM f.presentation (hn ▸ f'.presentation) e.move := by
  have h0 := Vertex.datum_fst_eq_zero Q Y hY f
  have h0' := Vertex.datum_fst_eq_zero Q Y hY f'
  rcases e.isElementary with hM | ⟨-, -, -, -, a, -⟩ | ⟨-, -, -, -, c, -⟩ | hA | hD
  · exact hM
  · have h2 : f.datum.1 2 = 0 := by simpa using congrFun h0 2
    have := a.isLt
    omega
  · have h2 : f.datum.1 c.1 = 0 := by simpa using congrFun h0 c.1
    have := c.2.isLt
    omega
  · have := congrFun hA.1 1
    rw [h0, h0'] at this
    simp at this
  · obtain ⟨-, -, -, -, a, -⟩ := hD
    have h1 : f.datum.1 1 = 0 := by simpa using congrFun h0 1
    have := a.isLt
    omega

variable {Q}

/-- `(id, k)` on a gluing of `Q_n` is a type M move through the same presentation, for every
framing `k`.
Catalogue: qt-def-type-m-edges-of-1. -/
theorem isTypeM_framedId {W : LabeledExtendedSurface L} {n : Fin 3 → ℕ} {Qn : QSurface S n}
    (p : QGluing Qn W.toExtendedSurface) (k : ℤ) : IsTypeM p p (framedId W k) :=
  ⟨Homeo.refl _, Homeo.refl _, rfl, fun _ => rfl⟩

variable {W W' : LabeledExtendedSurface L} {g : W.Hom W'}

/-- Exclusion: a type M move has a representative carrying the circles of `Q_n` in `W` (through
`p`) into the circles of `Q_n` in `W'` (through `p'`), so it keeps the decomposition read off the
two presentations.
Catalogue: qt-def-type-m-edges-of-1. -/
theorem IsTypeM.image_curves_subset {n : Fin 3 → ℕ} {Qn : QSurface S n}
    {p : QGluing Qn W.toExtendedSurface} {p' : QGluing Qn W'.toExtendedSurface}
    (hg : IsTypeM p p' g) :
    ∃ h : Homeo W.toExtendedSurface W'.toExtendedSurface,
      (Quot.mk _ h : MappingClass _ _) = g.toExtendedMorphism.mappingClass ∧
        h.toHomeomorph '' p.curves univ ⊆ p'.curves univ := by
  obtain ⟨k, h, hh, hk⟩ := hg
  refine ⟨h, hh, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  simp only [QGluing.curves, mem_univ, iUnion_true, mem_iUnion, mem_range] at hx ⊢
  obtain ⟨b, t, rfl⟩ := hx
  obtain ⟨j, hj⟩ := k.map_param b
  exact ⟨j, t, by simp only [QGluing.onCircle, hk, hj]⟩

/-- Degenerate case: between two gluings of `Q_000` every le-morphism is of type M.
Catalogue: qt-def-type-m-edges-of-1. -/
theorem isTypeM_of_zero {Qn : QSurface S 0} (p : QGluing Qn W.toExtendedSurface)
    (p' : QGluing Qn W'.toExtendedSurface) (g : W.Hom W') : IsTypeM p p' g :=
  ⟨Homeo.refl _, Quot.out g.toExtendedMorphism.mappingClass, Quot.out_eq _,
    fun y => (QSurface.isEmpty_carrier_zero Qn).elim y⟩

/-- A type F move has framing `0`.
Catalogue: qt-def-type-f-edges-of-1. -/
theorem IsTypeF.framing_eq_zero {n : Fin 3 → ℕ} {Qn : QSurface S n}
    {p : QGluing Qn W.toExtendedSurface} {p' : QGluing Qn W'.toExtendedSurface}
    (h : IsTypeF p p' g) : g.toExtendedMorphism.framing = 0 := h.1

/-- Degenerate case: a type F move needs two distinct pants: `Q_ijk` with `k ≥ 2`.
Catalogue: qt-def-type-f-edges-of-1. -/
theorem IsTypeF.two_le {n : Fin 3 → ℕ} {Qn : QSurface S n}
    {p : QGluing Qn W.toExtendedSurface} {p' : QGluing Qn W'.toExtendedSurface}
    (h : IsTypeF p p' g) : 2 ≤ n 2 := by
  obtain ⟨-, -, -, a, b, -, hab, -⟩ := h
  have := Fin.val_injective.ne hab
  have := a.isLt
  have := b.isLt
  omega

/-- Degenerate case: with nothing glued in the source presentation there is no type F move (its
two pants must be glued along their circles `1`).
Catalogue: qt-def-type-f-edges-of-1. -/
theorem IsTypeF.not_of_perm_eq_one {n : Fin 3 → ℕ} {Qn : QSurface S n}
    {p : QGluing Qn W.toExtendedSurface} (p' : QGluing Qn W'.toExtendedSurface)
    (hp : p.perm = 1) : ¬IsTypeF p p' g := by
  rintro ⟨-, -, -, a, b, -, hab, hperm, -⟩
  rw [hp, Equiv.Perm.one_apply] at hperm
  obtain ⟨hc, -⟩ := Qn.pieceCircle_inj hperm
  exact hab (eq_of_heq (Sigma.mk.inj_iff.1 hc).2)

/-- The sphere with four holes, glued from two pairs of pants, has a move of type F. It takes every
hole to the one before it.
Catalogue: qt-def-type-f-edges-of-1. -/
theorem exists_isTypeF (L : Type) [ModularFunctor.LabelSet L] :
    ∃ (Q : QSurface ComplementaryLemmas.stdPiece ![0, 0, 2]) (W : StandardSurface 4)
      (p : QGluing Q (W.labeled fun _ => (one : L)).toExtendedSurface)
      (g : (W.labeled fun _ => (one : L)).Hom (W.labeled fun _ => one)),
      IsTypeF p p g ∧ ∃ h : Homeo W.toExtendedSurface W.toExtendedSurface,
        (Quot.mk _ h : MappingClass _ _) = g.toExtendedMorphism.mappingClass ∧
          W.PermutesBoundary (finRotate 4).symm h :=
  ComplementaryLemmas.exists_isTypeF L

/-- A type S move has framing `0`.
Catalogue: qt-def-type-s-edges-of-1. -/
theorem IsTypeS.framing_eq_zero {n : Fin 3 → ℕ} {Qn : QSurface S n}
    {p : QGluing Qn W.toExtendedSurface} {p' : QGluing Qn W'.toExtendedSurface}
    (h : IsTypeS p p' g) : g.toExtendedMorphism.framing = 0 := h.1

/-- A type S move acts on an annulus or a pants component (never on a disk).
Catalogue: qt-def-type-s-edges-of-1. -/
theorem IsTypeS.exists_pos {n : Fin 3 → ℕ} {Qn : QSurface S n}
    {p : QGluing Qn W.toExtendedSurface} {p' : QGluing Qn W'.toExtendedSurface}
    (h : IsTypeS p p' g) : 0 < n 1 + n 2 := by
  obtain ⟨-, -, -, c, _, _, ht, -⟩ := h
  have hc : 0 < n c.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) c.2.isLt
  rcases ht with ⟨h2, -⟩ | ⟨h1, -⟩
  · rw [h2] at hc; omega
  · rw [h1] at hc; omega

/-- Degenerate case: with nothing glued in the source presentation there is no type S move (its
component must be self-glued).
Catalogue: qt-def-type-s-edges-of-1. -/
theorem IsTypeS.not_of_perm_eq_one {n : Fin 3 → ℕ} {Qn : QSurface S n}
    {p : QGluing Qn W.toExtendedSurface} (p' : QGluing Qn W'.toExtendedSurface)
    (hp : p.perm = 1) : ¬IsTypeS p p' g := by
  rintro ⟨-, -, -, ⟨t, x⟩, i, j, ht, -, hperm, -⟩
  rw [hp, Equiv.Perm.one_apply] at hperm
  have hij := eq_of_heq (Qn.pieceCircle_inj hperm).2
  dsimp only at ht i j hij
  rcases ht with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp [Fin.ext_iff] at hij

/-- A type A move has framing `0`.
Catalogue: qt-def-type-a-edges-of-1. -/
theorem IsTypeA.framing_eq_zero {n n' : Fin 3 → ℕ} {Qn : QSurface S n} {Qn' : QSurface S n'}
    {p : QGluing Qn W.toExtendedSurface} {p' : QGluing Qn' W'.toExtendedSurface}
    (h : IsTypeA p p' g) : g.toExtendedMorphism.framing = 0 := h.2.1

/-- A type A move goes from `Q_ijk` to `Q_{i,j+1,k}`.
Catalogue: qt-def-type-a-edges-of-1. -/
theorem IsTypeA.exists_counts {n n' : Fin 3 → ℕ} {Qn : QSurface S n} {Qn' : QSurface S n'}
    {p : QGluing Qn W.toExtendedSurface} {p' : QGluing Qn' W'.toExtendedSurface}
    (h : IsTypeA p p' g) : n' 0 = n 0 ∧ n' 1 = n 1 + 1 ∧ n' 2 = n 2 := by
  obtain ⟨hn, -⟩ := h
  subst hn
  exact ⟨Function.update_of_ne (by decide) _ _, Function.update_self _ _ _,
    Function.update_of_ne (by decide) _ _⟩

/-- A type A move adds two boundary circles to `Q_n` (those of the new annulus).
Catalogue: qt-def-type-a-edges-of-1. -/
theorem IsTypeA.card_boundaryIndex {n n' : Fin 3 → ℕ} {Qn : QSurface S n} {Qn' : QSurface S n'}
    {p : QGluing Qn W.toExtendedSurface} {p' : QGluing Qn' W'.toExtendedSurface}
    (h : IsTypeA p p' g) : Nat.card Qn'.boundaryIndex = Nat.card Qn.boundaryIndex + 2 := by
  obtain ⟨h0, h1, h2⟩ := h.exists_counts
  rw [Qn.card_boundaryIndex, Qn'.card_boundaryIndex, h0, h1, h2]
  ring

/-- Exclusion: no type A move goes between two gluings of the same `Q_n` (in particular a type A
move is never the identity through one presentation).
Catalogue: qt-def-type-a-edges-of-1. -/
theorem not_isTypeA_same {n : Fin 3 → ℕ} {Qn : QSurface S n}
    (p : QGluing Qn W.toExtendedSurface) (p' : QGluing Qn W'.toExtendedSurface) :
    ¬IsTypeA p p' g := by
  intro h
  have := h.exists_counts.2.1
  omega

/-- A type D move has framing `0`.
Catalogue: qt-def-type-d-edges-of-1. -/
theorem IsTypeD.framing_eq_zero {n n' : Fin 3 → ℕ} {Qn : QSurface S n} {Qn' : QSurface S n'}
    {p : QGluing Qn W.toExtendedSurface} {p' : QGluing Qn' W'.toExtendedSurface}
    (h : IsTypeD p p' g) : g.toExtendedMorphism.framing = 0 := h.2.1

/-- A type D move removes an annulus and keeps `χ = #D - #P` (it adds a disk and a pants).
Catalogue: qt-def-type-d-edges-of-1. -/
theorem IsTypeD.euler {n n' : Fin 3 → ℕ} {Qn : QSurface S n} {Qn' : QSurface S n'}
    {p : QGluing Qn W.toExtendedSurface} {p' : QGluing Qn' W'.toExtendedSurface}
    (h : IsTypeD p p' g) : (n' 0 : ℤ) - n' 2 = n 0 - n 2 ∧ n' 1 + 1 = n 1 := by
  obtain ⟨⟨h0, h1, h2⟩, -⟩ := h
  exact ⟨by omega, h1⟩

/-- The reordering of type D out of `Q_{i,1,k}` into `Q_{i+1,0,k+1}`, the disks and
pants keeping their indices (the new `D` and `P` come last); undefined on the one annulus. -/
def stdReorderingD (i k : ℕ) :
    QReordering (n := ![i, 1, k]) ![i + 1, 0, k + 1] {⟨1, ⟨0, zero_lt_one⟩⟩} := fun c =>
  ⟨c.1.2, by
    obtain ⟨⟨t, x⟩, hx⟩ := c
    have hx' : ¬(t = 1 ∧ (x : ℕ) = 0) := by
      rintro ⟨rfl, hx0⟩
      exact hx (Sigma.ext rfl (heq_of_eq (Fin.ext hx0)))
    have := x.isLt
    fin_cases t <;> simp_all <;> omega⟩

/-- Type D out of `Q_{i,1,k}` (a single annulus, `j = 1`) is not excluded: a framing-`0` move with a
representative which is the move of Figure 12 on the annulus and the identity elsewhere, through the
standard reordering (whose injectivity is proved here), is a type D move into `Q_{i+1,0,k+1}`.
Catalogue: qt-def-type-d-edges-of-1. -/
theorem isTypeD_of_one_annulus {i k : ℕ} {Qn : QSurface S ![i, 1, k]}
    {Qn' : QSurface S ![i + 1, 0, k + 1]} (p : QGluing Qn W.toExtendedSurface)
    (p' : QGluing Qn' W'.toExtendedSurface) (hg : g.toExtendedMorphism.framing = 0)
    (h : Homeo W.toExtendedSurface W'.toExtendedSurface)
    (hh : (Quot.mk _ h : MappingClass _ _) = g.toExtendedMorphism.mappingClass)
    (b : Fin (k + 1)) (d : Fin (i + 1))
    (hid : ∀ (c : {c // c ∉ ({⟨1, ⟨0, zero_lt_one⟩⟩} : Set (QIndex ![i, 1, k]))}) x,
      h.toHomeomorph (p.piece c.1 x) = p'.piece ⟨c.1.1, stdReorderingD i k c⟩ x)
    (hcap : p.IsCapOn L p' ⟨0, zero_lt_one⟩ b d h.toHomeomorph) : IsTypeD p p' g := by
  refine ⟨⟨rfl, rfl, rfl⟩, hg, h, hh, ⟨0, zero_lt_one⟩, stdReorderingD i k, b, d, ⟨?_, hid⟩, hcap⟩
  rintro ⟨⟨t, x⟩, hx⟩ ⟨⟨t', x'⟩, hx'⟩ hcc
  obtain ⟨rfl, hv⟩ := Sigma.mk.inj_iff.1 hcc
  have hv := congrArg Fin.val (eq_of_heq hv)
  simp only [stdReorderingD] at hv
  exact Subtype.ext (Sigma.ext rfl (heq_of_eq (Fin.ext hv)))

/-- Exclusion: no type D move goes between two gluings of the same `Q_n`.
Catalogue: qt-def-type-d-edges-of-1. -/
theorem not_isTypeD_same {n : Fin 3 → ℕ} {Qn : QSurface S n}
    (p : QGluing Qn W.toExtendedSurface) (p' : QGluing Qn W'.toExtendedSurface) :
    ¬IsTypeD p p' g := by
  intro h
  have := h.euler.2
  omega

variable (Q)

/-- Characterisation: `m(e) = f₂⁻¹ f₁` is the move `g` of `e`.
Catalogue: qt-def-the-le-morphism-m-e-associated-to-a-1-cell-of-1. -/
theorem edgeMorphism_eq_move {f f' : Vertex Q Y} (e : Edge Q Y f f') :
    edgeMorphism Q Y e = e.move :=
  rfl

/-- `m(e) = f₂⁻¹ f₁`: `f₂ ∘ m(e) = f₁`.
Catalogue: qt-def-the-le-morphism-m-e-associated-to-a-1-cell-of-1. -/
theorem comp_edgeMorphism {f f' : Vertex Q Y} (e : Edge Q Y f f') :
    f'.hom.toExtendedMorphism.comp (edgeMorphism Q Y e).toExtendedMorphism =
      f.hom.toExtendedMorphism :=
  e.comp_eq

/-- `m(e)` is elementary through the presentations carried by the two ends of `e`.
Catalogue: qt-def-the-le-morphism-m-e-associated-to-a-1-cell-of-1. -/
theorem isElementary_edgeMorphism {f f' : Vertex Q Y} (e : Edge Q Y f f') :
    IsElementary Q f.presentation f'.presentation (edgeMorphism Q Y e) :=
  e.isElementary

/-- Degenerate case: for `Y` empty, `m(e)` is of type M (both ends are on `Q_000`).
Catalogue: qt-def-the-le-morphism-m-e-associated-to-a-1-cell-of-1. -/
theorem isTypeM_edgeMorphism_of_isEmpty (hY : IsEmpty Y.toExtendedSurface.carrier)
    {f f' : Vertex Q Y} (e : Edge Q Y f f') :
    ∃ hn : f'.datum.1 = f.datum.1,
      IsTypeM f.presentation (hn ▸ f'.presentation) (edgeMorphism Q Y e) :=
  Edge.isTypeM_of_isEmpty Q Y hY e

/-- Every object of the diagram of `Γ¹(Y)` is the le-surface `((Q_n)_τ, l)` of its gluing data.
Catalogue: qt-con-the-diagram-of-le-surfaces-and-morphisms-associated-to-1. -/
theorem diagram_obj_eq (f : Vertex Q Y) : (diagram Q Y).obj f = f.datum.2.surface := rfl

/-- Degenerate case: for `Y` empty every object of the diagram has empty carrier.
Catalogue: qt-con-the-diagram-of-le-surfaces-and-morphisms-associated-to-1. -/
theorem isEmpty_diagram_obj (hY : IsEmpty Y.toExtendedSurface.carrier) (f : Vertex Q Y) :
    IsEmpty ((diagram Q Y).obj f).toExtendedSurface.carrier := by
  rw [diagram_obj_eq]
  exact isEmpty_dom_of_hom f.hom hY

/-- The diagram commutes over `Y`: `f₂ ∘ m(e) = f₁` for every 1-cell `e : f₁ ⟶ f₂`.
Catalogue: qt-con-the-diagram-of-le-surfaces-and-morphisms-associated-to-1. -/
theorem diagram_map_comp {f f' : Vertex Q Y} (e : f ⟶ f') :
    f'.hom.toExtendedMorphism.comp
      (LabeledExtendedSurface.Hom.toExtendedMorphism ((diagram Q Y).map e)) =
      f.hom.toExtendedMorphism :=
  comp_edgeMorphism Q Y e

end Reconstruction

end ModularFunctor

namespace Given_e971caa3

namespace GivenExample

def target : Prop :=
    ∃ (S : (t : Fin 3) → ModularFunctor.StandardSurface (HAdd.hAdd.{0, 0, 0} (↑t) 1))
      (n : Fin 3 → Nat)
      (Q : ModularFunctor.QSurface S n)
      (τ : Equiv.Perm.{1} (ExtendedSurface.boundaryIndex (ModularFunctor.QSurface.toExtendedSurface Q)))
      (s : ModularFunctor.QSurface.Glued Q τ),
      Nontrivial.{0} (ExtendedSurface.carrier (ModularFunctor.QSurface.Glued.toExtendedSurface s)) ∧
      Nontrivial.{0} (ExtendedSurface.boundaryIndex (ModularFunctor.QSurface.Glued.toExtendedSurface s)) ∧
      Function.Involutive τ ∧ ∃ i, τ i ≠ i

end GivenExample

section
open CategoryTheory Limits AlgebraicTopology Simplicial

namespace GivenExample

noncomputable section

section Top

end Top

end

end GivenExample

end

section
open CategoryTheory Limits AlgebraicTopology

namespace GivenExample

noncomputable section

end

end GivenExample

end

section
open Geometry Geometry.SimplicialComplex Set

namespace GivenExample

noncomputable section

end

end GivenExample

end

section
open Geometry Geometry.SimplicialComplex Set

namespace GivenExample

noncomputable section

section Graph

variable {V : Type} {F : Type} [AddCommGroup F] [Module ℝ F]

end Graph

section PLX

variable {V E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

end PLX

end

end GivenExample

end

section
open Geometry Geometry.SimplicialComplex Set

namespace GivenExample

noncomputable section

section Pt2

variable {ι : Type}

end Pt2

end

end GivenExample

namespace GivenExample

noncomputable section

section VLin

variable {N : ℕ} {V : Type} [Fintype V] {F : Type} [AddCommGroup F] [Module ℝ F]

end VLin

section TSeg

end TSeg

end

end GivenExample

end

section
open Geometry Geometry.SimplicialComplex Set

namespace GivenExample

noncomputable section

section TCyc

end TCyc

end

end GivenExample

end

section
open Geometry Geometry.SimplicialComplex Set

namespace GivenExample

noncomputable section

end

end GivenExample

end

section
open Geometry Geometry.SimplicialComplex Set

namespace GivenExample

noncomputable section

section Orient

variable {N : ℕ}

variable [DecidableEq (EN N)]

end Orient

end

end GivenExample

end

section
open Geometry Geometry.SimplicialComplex Set

namespace GivenExample

noncomputable section

section Bdry

variable {N : ℕ}

end Bdry

end

end GivenExample

end

section
open Geometry Geometry.SimplicialComplex Set

namespace GivenExample

noncomputable section

section ParamPL

variable {N : ℕ}

end ParamPL

end

end GivenExample

end

section
open Geometry Geometry.SimplicialComplex Set

namespace GivenExample

noncomputable section

namespace SData

variable {N : ℕ} {ι : Type} (D : SData N ι)

variable {D}

end SData

end

end GivenExample

end

section
open Geometry Geometry.SimplicialComplex Set

namespace GivenExample

section Checks

variable {N : ℕ}

end Checks

end GivenExample

end

section
open Geometry Geometry.SimplicialComplex Set Complex ComplexConjugate

namespace GivenExample

noncomputable section

section CircleMap

end CircleMap

end

end GivenExample

end

section
open Geometry Geometry.SimplicialComplex Set Complex ComplexConjugate

namespace GivenExample

noncomputable section

section ModelFns

end ModelFns

end

end GivenExample

end

section
open Geometry Geometry.SimplicialComplex Set Complex ComplexConjugate

namespace GivenExample

noncomputable section

section Sheet

variable {N : ℕ}

variable {X : Fin N → ℝ} {c : Fin N} {m : ℕ} {u : Fin (m + 1) → Fin N}

variable {h : ℝ → ℝ}

end Sheet

end

end GivenExample

end

section
open Geometry Geometry.SimplicialComplex Set Complex ComplexConjugate

namespace GivenExample

noncomputable section

section TwoSheets

variable {N : ℕ}

variable {X : Fin N → ℝ} {h : ℝ → ℝ} {ca cb : Fin N} {m : ℕ} {u l : Fin (m + 1) → Fin N}

end TwoSheets

end

end GivenExample

end

section
open Geometry Geometry.SimplicialComplex Set Complex ComplexConjugate

namespace GivenExample

noncomputable section

section FanData

variable {N : ℕ}

variable {X : Fin N → ℝ} {h : ℝ → ℝ} {c : Fin N} {m : ℕ} {u : Fin (m + 1) → Fin N}

end FanData

end

end GivenExample

end

section
open Geometry Geometry.SimplicialComplex Set Complex ComplexConjugate

namespace GivenExample

noncomputable section

section Params

variable {N : ℕ} {X : Fin N → ℝ} {h : ℝ → ℝ} {ca cb : Fin N} {m : ℕ} {u l : Fin (m + 1) → Fin N}

end Params

section Standard

open ModularFunctor

variable {n : ℕ} (D : SData 12 (Fin n)) (X : Fin 12 → ℝ) (h : ℝ → ℝ) {m : ℕ}
  (u l : Fin (m + 1) → Fin 12)

end Standard

end

end GivenExample

end

section
open Geometry Geometry.SimplicialComplex Set Complex ComplexConjugate ModularFunctor

namespace GivenExample

noncomputable section

end

end GivenExample

end

section
open Geometry Geometry.SimplicialComplex Set Complex ComplexConjugate ModularFunctor

namespace GivenExample

noncomputable section

end

end GivenExample

end

section
open Geometry Geometry.SimplicialComplex Set Complex ComplexConjugate ModularFunctor

namespace GivenExample

noncomputable section

end

end GivenExample

end

section
open Geometry Geometry.SimplicialComplex Set ModularFunctor

namespace GivenExample

noncomputable section

end

end GivenExample

end

section
open Geometry Geometry.SimplicialComplex Set

namespace GivenExample

noncomputable section

section VertexMaps

variable {N M : ℕ}

end VertexMaps

end

end GivenExample

end

section
open Geometry Geometry.SimplicialComplex Set ModularFunctor

namespace GivenExample

noncomputable section

section SMap

variable {N M : ℕ} {ι ι' : Type} {D : SData N ι} {D' : SData M ι'}

end SMap

lemma QI_cases (P : QIndex nQ → Prop) (h0 : P ⟨0, ⟨0, by decide⟩⟩) (h1 : P ⟨0, ⟨1, by decide⟩⟩)
    (h2 : P ⟨1, ⟨0, by decide⟩⟩) : ∀ c, P c := by
  rintro ⟨t, k, hk⟩
  fin_cases t
  · have hk' : k < 2 := hk
    interval_cases k
    · exact h0
    · exact h1
  · have hk' : k < 1 := hk
    interval_cases k
    exact h2
  · exact absurd hk (Nat.not_lt_zero k)

/-- the block of a component -/
def blk (c : QIndex nQ) : Fin 3 :=
  ⟨if c.1.val = 0 then c.2.val else 2, by
    have h1 := c.2.isLt
    have h2 : ∀ t : Fin 3, nQ t ≤ 2 := by decide
    have h3 := h2 c.1
    split_ifs <;> omega⟩

lemma blk_injective : Function.Injective blk := by
  intro c
  revert c
  refine QI_cases _ ?_ ?_ ?_ <;> refine QI_cases _ ?_ ?_ ?_ <;> intro h <;>
    first | rfl | exact absurd h (by decide)

lemma blk_tris : ∀ c : QIndex nQ, ∀ t ∈ sdT c.1, mapTri (sh (blk c)) t ∈ dataQ.tris := by
  refine QI_cases _ ?_ ?_ ?_
  · intro t ht
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem ht))
  · intro t ht
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem ht))
  · intro t ht
    exact List.mem_append_right _ (List.mem_map_of_mem ht)

lemma tris_blk : ∀ t ∈ dataQ.tris, ∃ c : QIndex nQ, ∃ t₀ ∈ sdT c.1, t = mapTri (sh (blk c)) t₀ := by
  intro t ht
  rcases List.mem_append.1 ht with ht | ht
  · rcases List.mem_append.1 ht with ht | ht
    · obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.1 ht
      exact ⟨⟨0, ⟨0, by decide⟩⟩, t₀, ht₀, rfl⟩
    · obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.1 ht
      exact ⟨⟨0, ⟨1, by decide⟩⟩, t₀, ht₀, rfl⟩
  · obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.1 ht
    exact ⟨⟨1, ⟨0, by decide⟩⟩, t₀, ht₀, rfl⟩

end

end GivenExample

end

section
open Geometry Geometry.SimplicialComplex Set ModularFunctor

namespace GivenExample

noncomputable section

/-- the inverse of the splitting of `Q` -/
def splitInv (p : Σ c : QIndex nQ, (stdS c.1).carrier) : dataQ.X :=
  smap (D := (packs p.1.1).D) (D' := dataQ) (sh (blk p.1)) (blk_tris p.1) p.2

lemma splitInv_coe (c : QIndex nQ) (y : (stdS c.1).carrier) :
    ((splitInv ⟨c, y⟩ : dataQ.X) : EN 36) = vm (sh (blk c)) (show (packs c.1).D.X from y).1 := rfl

lemma splitInv_continuous : Continuous splitInv :=
  continuous_sigma fun c =>
    (smap (D := (packs c.1).D) (D' := dataQ) (sh (blk c)) (blk_tris c)).continuous

lemma splitInv_bijective : Function.Bijective splitInv := by
  constructor
  · rintro ⟨c, y⟩ ⟨c', y'⟩ h
    have h' : vm (sh (blk c)) (show (packs c.1).D.X from y).1 =
        vm (sh (blk c')) (show (packs c'.1).D.X from y').1 := congrArg Subtype.val h
    have hb : blk c = blk c' := by
      by_contra hne
      have h2 := congrArg (pb (sh (blk c))) h'
      rw [pb_vm _ (sh_injective _), pb_vm_sh_ne hne] at h2
      obtain ⟨t, -, ht⟩ := mem_cplx_space.1 (show (packs c.1).D.X from y).2
      have h3 := ht.2.1
      rw [h2] at h3
      simp at h3
    obtain rfl := blk_injective hb
    have h2 := congrArg (pb (sh (blk c))) h'
    rw [pb_vm _ (sh_injective _), pb_vm _ (sh_injective _)] at h2
    have h3 : y = y' := Subtype.ext h2
    rw [h3]
  · intro z
    obtain ⟨t, ht, hz⟩ := mem_cplx_space.1 z.2
    obtain ⟨c, t₀, ht₀, rfl⟩ := tris_blk t ht
    rw [triSet_mapTri] at hz
    obtain ⟨hy, hval⟩ := vm_pb_of_mem (sh (blk c)) (sh_injective _) hz
    exact ⟨⟨c, ⟨pb (sh (blk c)) (z : EN 36), mem_cplx_space.2 ⟨t₀, ht₀, hy⟩⟩⟩, Subtype.ext hval⟩

instance (c : QIndex nQ) : CompactSpace (stdS c.1).carrier :=
  inferInstanceAs (CompactSpace (packs c.1).D.X)

/-- the splitting `Q ≅ ⊔ S c` -/
def splitQ : dataQ.X ≃ₜ Σ c : QIndex nQ, (stdS c.1).carrier :=
  (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective splitInv splitInv_bijective)
    splitInv_continuous).symm

lemma splitQ_symm_apply (p : Σ c : QIndex nQ, (stdS c.1).carrier) :
    splitQ.symm p = splitInv p := rfl

lemma blk_add_le : ∀ c : QIndex nQ, (blk c).val + c.1.val ≤ 3 := by
  refine QI_cases _ ?_ ?_ ?_ <;> decide

/-- the numbering of the boundary circles of `Q` -/
def cidx (p : Σ c : QIndex nQ, (stdS c.1).boundaryIndex) : Fin 4 :=
  ⟨(blk p.1).val + (show Fin (p.1.1.val + 1) from p.2).val, by
    have h1 := blk_add_le p.1
    have h2 := (show Fin (p.1.1.val + 1) from p.2).isLt
    omega⟩

/-- the inverse numbering -/
def cidxInv : Fin 4 → Σ c : QIndex nQ, (stdS c.1).boundaryIndex :=
  ![⟨⟨0, ⟨0, by decide⟩⟩, (0 : Fin 1)⟩, ⟨⟨0, ⟨1, by decide⟩⟩, (0 : Fin 1)⟩,
    ⟨⟨1, ⟨0, by decide⟩⟩, (0 : Fin 2)⟩, ⟨⟨1, ⟨0, by decide⟩⟩, (1 : Fin 2)⟩]

/-- the numbering of the boundary circles of `Q`, as an equivalence -/
def circQ : (Σ c : QIndex nQ, (stdS c.1).boundaryIndex) ≃ Fin 4 where
  toFun := cidx
  invFun := cidxInv
  left_inv := by
    rintro ⟨c, b⟩
    revert b
    revert c
    refine QI_cases _ ?_ ?_ ?_
    · intro b
      have hb : ∀ b : Fin 1, b = 0 := by decide
      rw [hb b]; rfl
    · intro b
      have hb : ∀ b : Fin 1, b = 0 := by decide
      rw [hb b]; rfl
    · intro b
      have hb : ∀ b : Fin 2, b = 0 ∨ b = 1 := by decide
      rcases hb b with rfl | rfl <;> rfl
  right_inv := by
    intro j
    fin_cases j <;> rfl

lemma cyc_blk : ∀ (c : QIndex nQ) (b : Fin (c.1.val + 1)) (i : Fin 4),
    sh (blk c) ((packs c.1).D.cyc b i) = dataQ.cyc (cidx ⟨c, b⟩) i := by
  refine QI_cases _ ?_ ?_ ?_ <;> decide

instance (c : QIndex nQ) : Nonempty (stdS c.1).carrier :=
  ⟨(stdS c.1).param (0 : Fin (c.1.val + 1)) (Qpt 0)⟩

/-- the surface `Q = D ⊔ D ⊔ A` as a `QSurface` -/
def QS : QSurface stdS nQ where
  toExtendedSurface := dataQ.toES dataQ_valid
  split := splitQ
  circle := circQ
  isSigmaUnionVia := by
    refine ⟨fun c b t => ?_, ?_, fun c => ?_, fun c x y => rfl, fun c c' _ x y => rfl⟩
    · refine (Homeomorph.eq_symm_apply splitQ).1 ?_
      exact (smap_param (D := (packs c.1).D) (D' := dataQ) (sh (blk c)) (blk_tris c)
        (packs c.1).hD dataQ_valid b (cidx ⟨c, b⟩) (cyc_blk c b) t).symm
    · show (⊤ : Submodule ℝ (realH1 dataQ.X)).map (realH1MapHomeomorph splitQ) =
        ⨆ c : QIndex nQ, (⊤ : Submodule ℝ (realH1 (stdS c.1).carrier)).map
          (realH1Map (ContinuousMap.sigmaMk c))
      rw [Submodule.map_top, LinearMap.range_eq_top.2 (realH1_homeo_surj splitQ)]
      symm
      rw [eq_top_iff]
      intro α _
      simp only [Submodule.map_top]
      exact sigma_h1_span (fun c : QIndex nQ => (stdS c.1).carrier) α
    · intro c₀ hc₀
      refine ⟨_, ?_, Relation.ReflTransGen.refl⟩
      exact smap_positive (D := (packs c.1).D) (D' := dataQ) (sh (blk c)) (blk_tris c)
        (packs c.1).hD dataQ_valid c₀ hc₀

end

end GivenExample

end

section
open Geometry Geometry.SimplicialComplex Set ModularFunctor

namespace GivenExample

noncomputable section

end

end GivenExample

end

section
open Geometry Geometry.SimplicialComplex Set ModularFunctor

namespace GivenExample

noncomputable section

end

end GivenExample

end

section
open Geometry Geometry.SimplicialComplex Set ModularFunctor

namespace GivenExample

noncomputable section

end

end GivenExample

end

section
open Geometry Geometry.SimplicialComplex Set ModularFunctor

namespace GivenExample

noncomputable section

section Isotopy

end Isotopy

section Collapse

variable {N : ℕ}

end Collapse

end

end GivenExample

end

section
open Geometry Geometry.SimplicialComplex Set ModularFunctor

namespace GivenExample

noncomputable section

end

end GivenExample

end

section
open Geometry Geometry.SimplicialComplex Set ModularFunctor

namespace GivenExample

noncomputable section

set_option maxRecDepth 8000 in
/-- the glued surface `Z` as a gluing of `Q` along `τ` -/
def ZG : QS.Glued tauQ where
  toExtendedSurface := dataZ.toES dataZ_valid
  equiv := gluedHomeo.symm
  isGluingVia := by
    refine ⟨tauQ_invol, ?_, fun x y => rfl, ?_, ?_⟩
    · have hsub : Subsingleton (realH1 (QS.toExtendedSurface.GluedSpace tauQ)) := h1Glued
      refine Submodule.ext fun x => ?_
      rw [Subsingleton.elim x 0]
      exact ⟨fun _ => Submodule.zero_mem _, fun _ => Submodule.zero_mem _⟩
    · intro c hc _
      obtain ⟨c₀, hc₀, p, s, hs0, hs1, hcs⟩ := hc
      have hpos := smap_positive nu nu_tris dataQ_valid dataZ_valid c₀ hc₀
      refine ⟨piQZ.comp c₀, hpos, Relation.ReflTransGen.single ?_⟩
      refine subchart_isotopic (piQZ.comp c₀) (chart_injective dataZ_valid _ hpos) _ p s hs0 hs1
        fun x y hy => ?_
      show piQZ (c x) = piQZ (c₀ y)
      rw [hcs x y hy]
    · intro j
      refine ⟨(![1, 2] : Fin 2 → Fin 4) j, tauQ_fix j, fun t => ?_⟩
      refine (Homeomorph.symm_apply_eq gluedHomeo).2 ?_
      exact (smap_param nu nu_tris dataQ_valid dataZ_valid ((![1, 2] : Fin 2 → Fin 4) j) j
        (nu_cycZ j) t).symm

end

/-- the statement of the problem -/
theorem solution : GivenExample.target := by
  refine ⟨stdS, nQ, QS, tauQ, ZG, ?_, ?_, tauQ_invol, tauQ_moves⟩
  · exact ⟨⟨⟨bv 25, bv25_mem⟩, ⟨bv 12, bv12_mem⟩, fun h =>
      absurd (bv_injective (congrArg Subtype.val h)) (by decide)⟩⟩
  · exact inferInstanceAs (Nontrivial (Fin 2))

end GivenExample

end

end Given_e971caa3

