/-
Squares with births spread along translations.
-/
import Canon.Lemmas.BordismPresentation.Generation.Assembly.HandleClasses
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.Spheres
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.Lift

/-!
# Squares with births along translations

A square with births for a piece gives one for each of its translates: the two births are composed
with the diffeomorphisms of the translation.  So it is enough to have one for each standard piece,
and there one equation of standard values gives the equation of values.

## Main results

* `BordismPresentation.Surgery.IsBirth.translate`, `comp_diffeo`, `diffeo_comp`: births composed
  with diffeomorphisms.
* `BordismPresentation.Surgery.reverse_square`: a square read backwards.
* `StandardPieces.hasBirthSquares_of_cells`: squares for standard pieces suffice.
* `StandardPieces.el_zero_standard`: the value of a standard birth followed by a diffeomorphism.
* `StandardPieces.hasBirthSquare_of_values`: a square from an equation of standard values.
-/

open scoped Manifold ContDiff
open CategoryTheory BordismB
open BordismPresentation.Generation

noncomputable section

namespace BordismPresentation.Surgery

universe w v u

variable {L M L' M' : ClosedOrientedManifold 2}

/-- A birth between diffeomorphisms is a birth. -/
theorem IsBirth.translate {x : L ⟶ M} (hx : IsBirth x) {a : L' ⟶ L} {b : M ⟶ M'}
    (ha : diffeoClasses 2 a) (hb : diffeoClasses 2 b) : IsBirth (a ≫ x ≫ b) := by
  obtain ⟨W, rfl, hW⟩ := hx
  obtain ⟨f, hf, g, hg, e⟩ := diffeoClasses.exists_eq_relabel W ha hb
  exact ⟨_, e, hW.relabel f hf g hg⟩

/-- A birth followed by a diffeomorphism is a birth. -/
theorem IsBirth.comp_diffeo {x : L ⟶ M} (hx : IsBirth x) {b : M ⟶ M'} (hb : diffeoClasses 2 b) :
    IsBirth (x ≫ b) := by
  simpa using hx.translate ((diffeoClasses 2).id_mem L) hb

/-- A birth after a diffeomorphism is a birth. -/
theorem IsBirth.diffeo_comp {x : L ⟶ M} (hx : IsBirth x) {a : L' ⟶ L} (ha : diffeoClasses 2 a) :
    IsBirth (a ≫ x) := by
  simpa using hx.translate ha ((diffeoClasses 2).id_mem M)

/-- A square with two composites on one side of each class, read backwards. -/
theorem reverse_square {A A₁ A' B B₁ B' : ClosedOrientedManifold 2} {c : A ⟶ B} {c' : A₁ ⟶ B₁}
    {s : A₁ ⟶ A'} {e : A' ⟶ A} {t : B₁ ⟶ B'} {d : B' ⟶ B} (h : c' ≫ t ≫ d = (s ≫ e) ≫ c)
    {d' : B ⟶ B'} (hd : Hom.reverse d = d') {t' : B' ⟶ B₁} (ht : Hom.reverse t = t')
    {e' : A ⟶ A'} (he : Hom.reverse e = e') {s' : A' ⟶ A₁} (hs : Hom.reverse s = s') :
    (d' ≫ t') ≫ (Hom.reverse c' : B₁ ⟶ A₁) = (Hom.reverse c : B ⟶ A) ≫ e' ≫ s' := by
  subst hd ht he hs
  simpa only [Hom.reverse_comp_eq] using congrArg (fun z : A₁ ⟶ B => (Hom.reverse z : B ⟶ A₁)) h

namespace StandardPieces

variable {D : Type u} [Category.{v} D] {ι : Type w} {Z : ι → ClosedOrientedManifold 2}
  {S : StandardPieces D Z}

/-- **A square for a piece gives one for its translates.** -/
theorem HasBirthSquare.of_translate {x : L ⟶ M} {x' : L' ⟶ M'} {p : Piece x} {q : Piece x'}
    {f : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L'.carrier} {hf : L.orientation.Preserves L'.orientation f}
    {g : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M'.carrier} {hg : M.orientation.Preserves M'.orientation g}
    (h : S.HasBirthSquare p) (t : p.IsTranslate f hf g hg q) : S.HasBirthSquare q := by
  obtain ⟨M₀, N₀, x₀, y₀, y₀', hx₀, q₀, hy₀', hj, heq, hout, hin, hborn, hval⟩ := h
  have hx₁ : IsBirth (CategoryStruct.comp (X := L')
      (Hom.ofDiffeo f.symm (preserves_symm f hf)) x₀) := by
    exact hx₀.diffeo_comp (diffeoClasses.ofDiffeo f.symm (preserves_symm f hf))
  have hy₁ : IsBirth (CategoryStruct.comp (X := M')
      (Hom.ofDiffeo g.symm (preserves_symm g hg)) y₀') := by
    exact hy₀'.diffeo_comp (diffeoClasses.ofDiffeo g.symm (preserves_symm g hg))
  have cx : x₀ ≫ Hom.ofDiffeo (Diffeomorph.refl (𝓡 2) M₀.carrier ∞) (preserves_refl M₀) =
      Hom.ofDiffeo f hf ≫ CategoryStruct.comp (X := L')
        (Hom.ofDiffeo f.symm (preserves_symm f hf)) x₀ := by
    rw [Hom.ofDiffeo_refl, ← Category.assoc]
    refine (Category.comp_id x₀).trans ?_
    exact ((congrArg (fun e : L ⟶ L => e ≫ x₀)
      (ClosedOrientedManifold.isoOfDiffeo f hf).hom_inv_id).trans (Category.id_comp x₀)).symm
  have cy : y₀' ≫ Hom.ofDiffeo (Diffeomorph.refl (𝓡 2) N₀.carrier ∞) (preserves_refl N₀) =
      Hom.ofDiffeo g hg ≫ CategoryStruct.comp (X := M')
        (Hom.ofDiffeo g.symm (preserves_symm g hg)) y₀' := by
    rw [Hom.ofDiffeo_refl, ← Category.assoc]
    refine (Category.comp_id y₀').trans ?_
    exact ((congrArg (fun e : M ⟶ M => e ≫ y₀')
      (ClosedOrientedManifold.isoOfDiffeo g hg).hom_inv_id).trans (Category.id_comp y₀')).symm
  refine ⟨M₀, N₀, _, y₀, _, hx₁, q₀, hy₁, hj.trans t.index_eq, ?_, ?_, ?_, fun hq v hv => ?_, ?_⟩
  · have e : x' = CategoryStruct.comp (X := L') (Hom.ofDiffeo f.symm (preserves_symm f hf))
        (x ≫ Hom.ofDiffeo g hg) :=
      ((ClosedOrientedManifold.isoOfDiffeo f hf).inv_comp_eq.2 t.comm).symm
    rw [e, Category.assoc, Category.assoc, heq, Category.assoc]
    refine congrArg _ (congrArg _ ?_)
    exact ((ClosedOrientedManifold.isoOfDiffeo g hg).hom_inv_id_assoc y₀').symm
  · cases hto : p.outCircle with
    | none =>
      have := t.outCircle
      rw [hto] at this hout
      cases hq : q.outCircle with
      | none =>
        cases h0 : q₀.outCircle with
        | none => exact .none
        | some _ => rw [h0] at hout; cases hout
      | some _ => rw [hq] at this; cases this
    | some a =>
      have hc := t.outCircle
      rw [hto] at hc hout
      cases hq : q.outCircle with
      | none => rw [hq] at hc; cases hc
      | some a' =>
        rw [hq] at hc
        cases h0 : q₀.outCircle with
        | none => rw [h0] at hout; cases hout
        | some b =>
          rw [h0] at hout
          obtain ⟨hsc⟩ := hc
          exact (Carried.translate hout cy).congr hsc (.refl _)
  · cases hto : p.inCircle with
    | none =>
      have := t.inCircle
      rw [hto] at this hin
      cases hq : q.inCircle with
      | none =>
        cases h0 : q₀.inCircle with
        | none => exact .none
        | some _ => rw [h0] at hin; cases hin
      | some _ => rw [hq] at this; cases this
    | some a =>
      have hc := t.inCircle
      rw [hto] at hc hin
      cases hq : q.inCircle with
      | none => rw [hq] at hc; cases hc
      | some a' =>
        rw [hq] at hc
        cases h0 : q₀.inCircle with
        | none => rw [h0] at hin; cases hin
        | some b =>
          rw [h0] at hin
          obtain ⟨hsc⟩ := hc
          exact (Carried.translate hin cx).congr hsc (.refl _)
  · intro hb
    exact hborn (t.index_eq.trans hq) v hv ((isBorn_iff_of_comm cy v).1 hb)
  · have tx : (Piece.zero hx₀).IsTranslate f hf (Diffeomorph.refl (𝓡 2) M₀.carrier ∞)
        (preserves_refl M₀) (Piece.zero hx₁) := ⟨cx, rfl, .none, .none⟩
    have ty : (Piece.zero hy₀').IsTranslate g hg (Diffeomorph.refl (𝓡 2) N₀.carrier ∞)
        (preserves_refl N₀) (Piece.zero hy₁) := ⟨cy, rfl, .none, .none⟩
    have hh := S.natural_el _ _ _ _ t
    rw [el_eq_mapOf_comp tx, el_eq_mapOf_comp ty, ← Category.assoc (S.el p), hh,
      Category.assoc, Category.assoc] at hval
    have : IsIso (S.mapOf _ (diffeoClasses.ofDiffeo f hf)) :=
      ⟨S.mapOf _ (diffeoClasses.ofDiffeo f.symm (preserves_symm f hf)), by
        rw [mapOf_trans]
        exact (S.map_congr (congrArg S.transport (ofDiffeo_congr f.symm_apply_apply)) _ _).trans
          (mapOf_refl L), by
        rw [mapOf_trans]
        exact (S.map_congr (congrArg S.transport (ofDiffeo_congr f.apply_symm_apply)) _ _).trans
          (mapOf_refl L')⟩
    exact (cancel_epi _).1 hval

/-- **Squares for the standard pieces suffice.** -/
theorem hasBirthSquares_of_cells (h : ∀ c : S.Cell, S.HasBirthSquare (S.piece c)) :
    S.HasBirthSquares := fun q => by
  obtain ⟨c, f, hf, g, hg, t⟩ := S.exists_translate q
  exact (h c).of_translate t

/-- **The value of a standard birth followed by a diffeomorphism.** -/
theorem el_zero_standard {b : S.Cell} {i : ι} (hb : (S.piece b).index = 0)
    (σ : (Z (S.tgt b)).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (Z i).carrier)
    (hσ : (Z (S.tgt b)).orientation.Preserves (Z i).orientation σ) {x : Z (S.src b) ⟶ Z i}
    (hx : IsBirth x) (e : x = S.cls b ≫ Hom.ofDiffeo σ hσ) :
    (S.standardIso (S.src b)).inv ≫ S.el (Piece.zero hx) ≫ (S.standardIso i).hom =
      S.cell b ≫ S.mapD σ hσ := by
  have t : (S.piece b).IsTranslate (Diffeomorph.refl (𝓡 2) (Z (S.src b)).carrier ∞)
      (preserves_refl _) σ hσ (Piece.zero hx) := by
    refine ⟨(ofDiffeo_refl_comp x).trans e |>.symm, hb, ?_, ?_⟩
    all_goals
      cases hp : S.piece b <;> first
        | exact .none
        | simp [hp, Piece.index] at hb
  rw [← el_comp_mapOf t, ← S.el_standard b]
  show _ = _ ≫ S.map _ _
  rw [← S.mapOf_standard _ (diffeoClasses.ofDiffeo σ hσ)]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- **A square from an equation of standard values.** -/
theorem hasBirthSquare_of_values {c c' : S.Cell} {x : Z (S.src c) ⟶ Z (S.src c')}
    {y' : Z (S.tgt c) ⟶ Z (S.tgt c')} (hx : IsBirth x) (hy' : IsBirth y')
    (hi : (S.piece c').index = (S.piece c).index) (he : x ≫ S.cls c' = S.cls c ≫ y')
    (hout : Carried y' (S.piece c).outCircle (S.piece c').outCircle)
    (hin : Carried x (S.piece c).inCircle (S.piece c').inCircle)
    (hborn : (S.piece c).index = 0 → ∀ v, IsBorn (S.cls c') v → ¬IsBorn y' v)
    {vx : S.obj (S.src c) ⟶ S.obj (S.src c')} {vy : S.obj (S.tgt c) ⟶ S.obj (S.tgt c')}
    (ex : (S.standardIso _).inv ≫ S.el (Piece.zero hx) ≫ (S.standardIso _).hom = vx)
    (ey : (S.standardIso _).inv ≫ S.el (Piece.zero hy') ≫ (S.standardIso _).hom = vy)
    (hv : vx ≫ S.cell c' = S.cell c ≫ vy) : S.HasBirthSquare (S.piece c) := by
  refine ⟨_, _, x, S.cls c', y', hx, S.piece c', hy', hi, he, hout, hin, hborn, ?_⟩
  rw [← cancel_epi (S.standardIso (S.src c)).inv, ← cancel_mono (S.standardIso (S.tgt c')).hom]
  subst ex ey
  rw [← S.el_standard c, ← S.el_standard c'] at hv
  simpa only [Category.assoc, Iso.hom_inv_id_assoc] using hv

end StandardPieces

end BordismPresentation.Surgery
