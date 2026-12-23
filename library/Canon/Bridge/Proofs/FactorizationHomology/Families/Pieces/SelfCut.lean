/-
Coherent data extended from pieces agree with the given ones on families of pieces.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.Pieces.Extend
import Canon.Lemmas.PrOperad.CellMap.EdgeGauge

/-!
# Pieces cut by themselves

When every piece is cut by itself, a family of pieces is the family of its pieces up to the
numbering, and the morphism to it from its pieces is that renumbering.  So the extension of data
on families of pieces to families of cut objects has, at the morphisms of families of pieces,
values isomorphic to the given ones, naturally in classes of paths and compatibly with
composition and identities.

* `Cutting.CutsBySelf`: every piece is cut by itself.
* `PiecesPseudo.selfCell`: the agreement; `selfCell_natural`, `selfCell_comp`.
-/

universe w

open CategoryTheory InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

section Cutting

variable {C : Type (w + 2)} [Category.{w + 1} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type (w + 1)} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {κ : Type} {piece : κ → C} {P : C → Prop}

/-- Every piece is cut into itself. -/
structure Cutting.CutsBySelf (d : Cutting U piece P) : Prop where
  prop_piece : ∀ a, P (piece a)
  card_piece : ∀ a h, d.card (piece a) h = 1
  colour_piece : ∀ a h b, d.colour (piece a) h b = a
  incl_piece : ∀ a h b, d.incl (piece a) h b = eqToHom (congrArg piece (colour_piece a h b))

/-- The member of an equality of families of pieces. -/
theorem eqToHom_pieces_component (Q : FamClass U hC) {p q : Σ n, Fin n → κ} (hp : p = q)
    (h : (Q.pieces piece p.2).fam = (Q.pieces piece q.2).fam) (i : Fin p.1) (j : Fin q.1)
    (hj : (i : ℕ) = j) (e : piece (p.2 i) = piece (q.2 j)) :
    (eqToHom h).1 i =
      (Sum.inr ⟨j, eqToHom e⟩ :
        OperadicNerve.Fam.Component (Q.pieces piece p.2).fam (Q.pieces piece q.2).fam i) := by
  subst hp
  obtain rfl : i = j := Fin.ext hj
  rfl

namespace Cutting

variable {Q : FamClass U hC} {d : Cutting U piece P} (hs : d.CutsBySelf)

/-- A family of pieces, as a family of cut objects. -/
abbrev CutsBySelf.fam (hs : d.CutsBySelf) (Q : FamClass U hC) {n : ℕ} (c : Fin n → κ) : Q.In P :=
  ⟨Q.pieces piece c, fun i => hs.prop_piece (c i)⟩

variable {n : ℕ} (c : Fin n → κ)
include hs

theorem CutsBySelf.flatCard_fam : d.flatCard (hs.fam Q c) = n := by
  simp only [Cutting.flatCard, Cutting.memberCard, hs.card_piece, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

theorem CutsBySelf.cast_place (j : Fin n) (b : Fin (d.memberCard (hs.fam Q c) j)) :
    Fin.cast (hs.flatCard_fam c) (d.place (hs.fam Q c) ⟨j, b⟩) = j := by
  refine Fin.ext ?_
  have hb : (b : ℕ) = 0 := by
    have h := b.2
    have : d.memberCard (hs.fam Q c) j = 1 := hs.card_piece _ _
    omega
  change ((finSigmaFinEquiv ⟨j, b⟩ : Fin _) : ℕ) = _
  rw [finSigmaFinEquiv_apply, hb, Nat.add_zero]
  exact (Finset.sum_congr rfl fun i _ => hs.card_piece _ _).trans (by simp)

/-- The pieces over a family of pieces have its kinds, in its order. -/
theorem CutsBySelf.flat_eq :
    (⟨d.flatCard (hs.fam Q c), d.flatColour (hs.fam Q c)⟩ : Σ n, Fin n → κ) = ⟨n, c⟩ := by
  refine Sigma.ext (hs.flatCard_fam c) ((Fin.heq_fun_iff (hs.flatCard_fam c)).2 fun i => ?_)
  obtain ⟨⟨j, b⟩, rfl⟩ := (d.place (hs.fam Q c)).surjective i
  refine (d.flatColour_place (hs.fam Q c) j b).trans ((hs.colour_piece _ _ b).trans ?_)
  exact congrArg c (Fin.ext (congrArg Fin.val (hs.cast_place c j b)).symm)

/-- The pieces over a family of pieces are that family. -/
theorem CutsBySelf.union_fam (hd : d.IsSeparated Q) :
    hd.unionHom (hs.fam Q c) =
      eqToHom (congrArg (fun p : Σ n, Fin n → κ => Q.pieces piece p.2) (hs.flat_eq c)) := by
  have key : ∀ {X Y : Q.Wide} (h : X = Y), (eqToHom h).1 = eqToHom (congrArg (·.fam) h) := by
    rintro X _ rfl
    rfl
  refine FamClass.wide_ext (Subtype.ext (funext fun i => ?_))
  obtain ⟨⟨j, b⟩, rfl⟩ := (d.place (hs.fam Q c)).surjective i
  rw [key]
  have hj := (hs.cast_place (Q := Q) c j b).symm
  have he := eqToHom_pieces_component Q (hs.flat_eq (Q := Q) c)
    (congrArg (fun p : Σ n, Fin n → κ => (Q.pieces piece p.2).fam) (hs.flat_eq c))
    (d.place (hs.fam Q c) ⟨j, b⟩) j (congrArg Fin.val hj).symm
    (congrArg piece ((d.flatColour_place (hs.fam Q c) j b).trans (hs.colour_piece _ _ b)))
  refine (d.union_place (hs.fam Q c) j b).trans (Eq.trans ?_ he.symm)
  rw [hs.incl_piece, eqToHom_trans]

end Cutting

end Cutting

section Agreement

open PrTensor PrTensor.PrOp.Fam CellMap

variable {k : Type w} [CommRing k] {C : Type (w + 2)} [Category.{w + 1} C]
  [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {U : C ⥤ Type (w + 1)}
  {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {Q : FamClass U hC} {κ : Type} {piece : κ → C} {P : C → Prop}
  {d : Cutting U piece P} {A : κ → Pr.{w, w, w+1} k} (hs : d.CutsBySelf)

theorem functor_eqToHom_eval {p q : Σ n, Fin n → κ} (hp : p = q)
    (h : piecesValue A p.2 = piecesValue A q.2) (i : Fin p.1) (j : Fin q.1) (hj : (i : ℕ) = j)
    (hi : A (p.2 i) = A (q.2 j)) :
    Hom.functor (eqToHom h) ⋙ Pi.eval (fun l => (A (q.2 l)).carrier) j =
      Pi.eval (fun l => (A (p.2 l)).carrier) i ⋙ carrierCast hi := by
  subst hp
  obtain rfl : i = j := Fin.ext hj
  rfl

namespace Cutting.CutsBySelf

include hs

/-- A family of pieces has the categories of its pieces. -/
theorem memberValues_fam {n : ℕ} (c : Fin n → κ) :
    d.memberValues A (hs.fam Q c) = piecesValue A c :=
  congrArg PrOp.Fam.of (funext fun _ =>
    (d.value_eq_of_card_eq_one A (hs.card_piece _ _)
      ⟨0, zero_lt_one.trans_eq (hs.card_piece _ _).symm⟩).trans
        (congrArg A (hs.colour_piece _ _ _)))

/-- The morphism from the pieces over a family of pieces is the renumbering. -/
theorem leg_fam {n : ℕ} (c : Fin n → κ) :
    d.leg A (hs.fam Q c) = eqToHom ((congrArg (fun p : Σ n, Fin n → κ => piecesValue A p.2)
      (hs.flat_eq c)).trans (hs.memberValues_fam c).symm) := by
  have hcomp : ∀ {X Y Z : PrOp.Fam.{w} k} (h : X = Y) (h' : Y = Z) (h'' : X = Z),
      eqToHom h'' = eqToHom h ≫ eqToHom h' := by
    rintro X _ _ rfl rfl h''
    exact (Category.id_comp _).symm
  refine Hom.ext' (funext fun i => ?_) (Functor.pi_ext _ _ fun j => ?_)
  · obtain ⟨⟨j, b⟩, rfl⟩ := (d.place (hs.fam Q c)).surjective i
    have key : ∀ {p : Σ n, Fin n → κ} {Φ : PrOp.Fam.{w} k} (_ : p = ⟨n, c⟩)
        (h : piecesValue A p.2 = Φ) (hΦ : Φ.1 = n) (h₁ : p.1 = n) (i : Fin p.1),
        Hom.index (eqToHom h) i = some (Fin.cast hΦ.symm (Fin.cast h₁ i)) := by
      rintro p Φ rfl rfl hΦ h₁ i
      rfl
    refine (d.index_union_place (hs.fam Q c) j b).trans (Eq.symm ?_)
    refine (key (hs.flat_eq (Q := Q) c) _ rfl (hs.flatCard_fam c) _).trans (congrArg some ?_)
    exact hs.cast_place c j b
  · let a : Fin (d.memberCard (hs.fam Q c) j) :=
      ⟨0, zero_lt_one.trans_eq (hs.card_piece _ _).symm⟩
    have hd := d.unionFunctor_of_card_eq_one A (hs.card_piece (c j) (hs.prop_piece _)) a
    have hv : A (d.colour _ (hs.prop_piece (c j)) a) = A (c j) :=
      congrArg A (hs.colour_piece _ _ _)
    have key : ∀ {Φ : Fin n → Pr.{w, w, w+1} k} (hΦ : (fun l => A (c l)) = Φ)
        (h : piecesValue A (d.flatColour (hs.fam Q c)) = PrOp.Fam.of Φ)
        (hi : A (d.flatColour (hs.fam Q c) (d.place (hs.fam Q c) ⟨j, a⟩)) = Φ j),
        Hom.functor (eqToHom h) ⋙ Pi.eval (fun l => (Φ l).carrier) j =
          Pi.eval (fun l => (A (d.flatColour (hs.fam Q c) l)).carrier)
            (d.place (hs.fam Q c) ⟨j, a⟩) ⋙ carrierCast hi := by
      rintro Φ rfl h hi
      exact functor_eqToHom_eval (A := A) (hs.flat_eq (Q := Q) c) h
        (d.place (hs.fam Q c) ⟨j, a⟩) j (congrArg Fin.val (hs.cast_place c j a)) hi
    refine Eq.trans ?_ (key (funext fun l => (congrArg A (hs.colour_piece _ _
      ⟨0, zero_lt_one.trans_eq (hs.card_piece _ _).symm⟩)).symm.trans
        (d.value_eq_of_card_eq_one A (hs.card_piece _ _) _).symm) _
      ((congrArg A (d.flatColour_place (hs.fam Q c) j a)).trans
        (d.value_eq_of_card_eq_one A (hs.card_piece _ _) a).symm)).symm
    have last : ∀ {n : ℕ} {B : Fin n → Pr.{w, w, w+1} k} {X : Type (w + 1)} [Category.{w} X]
        {D : Pr.{w, w, w+1} k} (T : (∀ b, (B b).carrier) ⥤ D.carrier) (a : Fin n)
        (hv : D = B a) (_ : T ⋙ carrierCast hv = Pi.eval (fun b => (B b).carrier) a)
        {B' : Pr.{w, w, w+1} k} (E : X ⥤ B'.carrier) (hB : B' = B a)
        (G : X ⥤ ∀ b, (B b).carrier)
        (_ : G ⋙ Pi.eval (fun b => (B b).carrier) a = E ⋙ carrierCast hB),
        G ⋙ T = E ⋙ carrierCast (hB.trans hv.symm) := by
      intro n B X _ D T a hv hT B' E hB G hG
      subst hB hv
      rw [show T = Pi.eval (fun b => (B b).carrier) a from (Functor.comp_id T).symm.trans hT]
      exact hG
    exact (d.functor_leg_eval A (hs.fam Q c) j).trans
      (last _ a _ hd _ (congrArg A (d.flatColour_place (hs.fam Q c) j a)) _ rfl)

end Cutting.CutsBySelf

theorem map_id_class {X : Type (w + 1)} [TopologicalSpace X] {a b : X}
    (q : Path.Homotopic.Quotient a b) : q.map (ContinuousMap.id X) = q := by
  induction q using Quotient.ind with | _ γ => rfl

/-- An isomorphism between composites with identities, without them. -/
def unpad {X Y : PrOp.Fam.{w} k} {G F : X ⟶ Y} (s : 𝟙 X ≫ G ⟶ F ≫ 𝟙 Y) : G ⟶ F :=
  eqToHom (Category.id_comp G).symm ≫ s ≫ eqToHom (Category.comp_id F)

theorem cellApp_unpad {X Y : PrOp.Fam.{w} k} {G F : X ⟶ Y} (s : 𝟙 X ≫ G ⟶ F ≫ 𝟙 Y)
    (x : X.total) : cellApp (unpad s) x = cellApp s x := by
  refine (cellApp_comp _ _ x).trans ((congrArg₂ (· ≫ ·) ((cellApp_eqToHom _ x).trans
    (eqToHom_refl _ rfl)) ((cellApp_comp _ _ x).trans (congrArg (_ ≫ ·)
      ((cellApp_eqToHom _ x).trans (eqToHom_refl _ rfl))))).trans ?_)
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- A cell through renumberings, read between the renumbered families. -/
def unnumberCell {p q : Σ n, Fin n → κ} {m n : ℕ} {c : Fin m → κ} {e : Fin n → κ}
    (hp : p = ⟨m, c⟩) (hq : q = ⟨n, e⟩) {Φ Ψ : PrOp.Fam.{w} k} (hΦ : Φ = piecesValue A c)
    (hΨ : Ψ = piecesValue A e) {eX : piecesValue A p.2 ⟶ Φ} {eY : piecesValue A q.2 ⟶ Ψ}
    (hX : eX = eqToHom ((congrArg (fun p : Σ n, Fin n → κ => piecesValue A p.2) hp).trans hΦ.symm))
    (hY : eY = eqToHom ((congrArg (fun p : Σ n, Fin n → κ => piecesValue A p.2) hq).trans hΨ.symm))
    (V : PiecesPseudo k Q piece A) {f : Q.pieces piece c ⟶ Q.pieces piece e}
    {L : Q.pieces piece p.2 ⟶ Q.pieces piece q.2}
    (hL : L = eqToHom (congrArg (fun p : Σ n, Fin n → κ => Q.pieces piece p.2) hp) ≫ f ≫
      eqToHom (congrArg (fun p : Σ n, Fin n → κ => Q.pieces piece p.2) hq.symm))
    {G : Φ ⟶ Ψ} (s : eX ≫ G ⟶ (V.val p.2 q.2).obj ⟨L⟩ ≫ eY) :
    (readHom hΦ hΨ).obj G ⟶ (V.val c e).obj ⟨f⟩ := by
  subst hp hq hΦ hΨ hX hY
  obtain rfl : L = f := hL.trans ((Category.id_comp _).trans (Category.comp_id f))
  exact unpad s

theorem unnumberCell_natural {p q : Σ n, Fin n → κ} {m n : ℕ} {c : Fin m → κ} {e : Fin n → κ}
    (hp : p = ⟨m, c⟩) (hq : q = ⟨n, e⟩) {Φ Ψ : PrOp.Fam.{w} k} (hΦ : Φ = piecesValue A c)
    (hΨ : Ψ = piecesValue A e) {eX : piecesValue A p.2 ⟶ Φ} {eY : piecesValue A q.2 ⟶ Ψ}
    (hX : eX = eqToHom ((congrArg (fun p : Σ n, Fin n → κ => piecesValue A p.2) hp).trans hΦ.symm))
    (hY : eY = eqToHom ((congrArg (fun p : Σ n, Fin n → κ => piecesValue A p.2) hq).trans hΨ.symm))
    (V : PiecesPseudo k Q piece A) {f f' : Q.pieces piece c ⟶ Q.pieces piece e}
    (T : C(Q.pieces piece c ⟶ Q.pieces piece e, Q.pieces piece p.2 ⟶ Q.pieces piece q.2))
    (hT : ∀ f, T f = eqToHom (congrArg (fun p : Σ n, Fin n → κ => Q.pieces piece p.2) hp) ≫ f ≫
      eqToHom (congrArg (fun p : Σ n, Fin n → κ => Q.pieces piece p.2) hq.symm))
    {G G' : Φ ⟶ Ψ} (a : G ⟶ G') (s : eX ≫ G ⟶ (V.val p.2 q.2).obj ⟨T f⟩ ≫ eY)
    (s' : eX ≫ G' ⟶ (V.val p.2 q.2).obj ⟨T f'⟩ ≫ eY) (γ : Path.Homotopic.Quotient f f')
    (h : ∀ x, cellApp a ((Hom.functor eX).obj x) ≫ cellApp s' x =
      cellApp s x ≫ (Hom.functor eY).map
        (cellApp ((V.val p.2 q.2).map (X := ⟨T f⟩) (Y := ⟨T f'⟩) (γ.map T)) x)) :
    (readHom hΦ hΨ).map a ≫ unnumberCell hp hq hΦ hΨ hX hY V (hT f') s' =
      unnumberCell hp hq hΦ hΨ hX hY V (hT f) s ≫
        (V.val c e).map (X := ⟨f⟩) (Y := ⟨f'⟩) γ := by
  subst hp hq hΦ hΨ hX hY
  obtain rfl : T = ContinuousMap.id _ :=
    ContinuousMap.ext fun f => (hT f).trans ((Category.id_comp _).trans (Category.comp_id f))
  refine cell_ext fun x => ?_
  have := h x
  rw [map_id_class] at this
  refine (cellApp_comp _ _ x).trans (Eq.trans ?_ (cellApp_comp _ _ x).symm)
  exact (congrArg (_ ≫ ·) (cellApp_unpad s' x)).trans
    (this.trans (congrArg (· ≫ _) (cellApp_unpad s x).symm))

theorem unnumberCell_comp {p q r : Σ n, Fin n → κ} {l m n : ℕ} {b : Fin l → κ} {c : Fin m → κ}
    {e : Fin n → κ} (hp : p = ⟨l, b⟩) (hq : q = ⟨m, c⟩) (hr : r = ⟨n, e⟩)
    {Φ Ψ Ω : PrOp.Fam.{w} k} (hΦ : Φ = piecesValue A b) (hΨ : Ψ = piecesValue A c)
    (hΩ : Ω = piecesValue A e) {eX : piecesValue A p.2 ⟶ Φ} {eY : piecesValue A q.2 ⟶ Ψ}
    {eZ : piecesValue A r.2 ⟶ Ω}
    (hX : eX = eqToHom ((congrArg (fun p : Σ n, Fin n → κ => piecesValue A p.2) hp).trans hΦ.symm))
    (hY : eY = eqToHom ((congrArg (fun p : Σ n, Fin n → κ => piecesValue A p.2) hq).trans hΨ.symm))
    (hZ : eZ = eqToHom ((congrArg (fun p : Σ n, Fin n → κ => piecesValue A p.2) hr).trans hΩ.symm))
    (V : PiecesPseudo k Q piece A) (f : Q.pieces piece b ⟶ Q.pieces piece c)
    (g : Q.pieces piece c ⟶ Q.pieces piece e) {L : Q.pieces piece p.2 ⟶ Q.pieces piece q.2}
    {L' : Q.pieces piece q.2 ⟶ Q.pieces piece r.2} {L'' : Q.pieces piece p.2 ⟶ Q.pieces piece r.2}
    (hL : L = eqToHom (congrArg (fun p : Σ n, Fin n → κ => Q.pieces piece p.2) hp) ≫ f ≫
      eqToHom (congrArg (fun p : Σ n, Fin n → κ => Q.pieces piece p.2) hq.symm))
    (hL' : L' = eqToHom (congrArg (fun p : Σ n, Fin n → κ => Q.pieces piece p.2) hq) ≫ g ≫
      eqToHom (congrArg (fun p : Σ n, Fin n → κ => Q.pieces piece p.2) hr.symm))
    (hL'' : L'' = eqToHom (congrArg (fun p : Σ n, Fin n → κ => Q.pieces piece p.2) hp) ≫
      (f ≫ g) ≫ eqToHom (congrArg (fun p : Σ n, Fin n → κ => Q.pieces piece p.2) hr.symm))
    (hcat : L ≫ L' = L'') {G : Φ ⟶ Ψ} {G' : Ψ ⟶ Ω} {G'' : Φ ⟶ Ω} (μ : G'' ⟶ G ≫ G')
    (s : eX ≫ G ⟶ (V.val p.2 q.2).obj ⟨L⟩ ≫ eY) (s' : eY ≫ G' ⟶ (V.val q.2 r.2).obj ⟨L'⟩ ≫ eZ)
    (s'' : eX ≫ G'' ⟶ (V.val p.2 r.2).obj ⟨L''⟩ ≫ eZ)
    (h : ∀ x, cellApp μ ((Hom.functor eX).obj x) ≫ (Hom.functor G').map (cellApp s x) ≫
        cellApp s' ((Hom.functor ((V.val p.2 q.2).obj ⟨L⟩)).obj x) =
      cellApp s'' x ≫ (Hom.functor eZ).map (cellApp (V.comp L L' L'' hcat) x)) :
    (readHom hΦ hΩ).map μ ≫ eqToHom (readHom_comp hΦ hΨ hΩ G G') ≫
        hcomp (unnumberCell hp hq hΦ hΨ hX hY V hL s) (unnumberCell hq hr hΨ hΩ hY hZ V hL' s') =
      unnumberCell hp hr hΦ hΩ hX hZ V hL'' s'' ≫ V.comp f g (f ≫ g) rfl := by
  subst hp hq hr hΦ hΨ hΩ hX hY hZ
  obtain rfl : L = f := hL.trans ((Category.id_comp _).trans (Category.comp_id f))
  obtain rfl : L' = g := hL'.trans ((Category.id_comp _).trans (Category.comp_id g))
  obtain rfl : L'' = L ≫ L' := hcat.symm
  refine cell_ext fun x => ?_
  refine (cellApp_comp _ _ x).trans (Eq.trans ?_ (cellApp_comp _ _ x).symm)
  refine (congrArg (_ ≫ ·) ((cellApp_comp _ _ x).trans
    ((congrArg (· ≫ _) ((cellApp_eqToHom _ x).trans (eqToHom_refl _ rfl))).trans
      ((Category.id_comp _).trans ((cellApp_hcomp' _ _ x).trans (congrArg₂ (· ≫ ·)
        (congrArg _ (cellApp_unpad s x)) (cellApp_unpad s' _))))))).trans ?_
  exact (h x).trans (congrArg (· ≫ _) (cellApp_unpad s'' x).symm)

namespace PiecesPseudo

variable (V : PiecesPseudo k Q piece A) (hd : d.IsSeparated Q) {l m n : ℕ} {b : Fin l → κ}
  {c : Fin m → κ} {e : Fin n → κ}

include hs hd in
omit [CommRing k] in
theorem lift_self (f : Q.pieces piece c ⟶ Q.pieces piece e) :
    hd.lift (X := hs.fam Q c) (Y := hs.fam Q e) f =
      eqToHom (congrArg (fun p : Σ n, Fin n → κ => Q.pieces piece p.2) (hs.flat_eq c)) ≫ f ≫
        eqToHom (congrArg (fun p : Σ n, Fin n → κ => Q.pieces piece p.2) (hs.flat_eq e).symm) := by
  refine hd.lift_unique (X := hs.fam Q c) (Y := hs.fam Q e) f _ ?_
  rw [hs.union_fam, hs.union_fam, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id]

/-- On families of pieces the extension has values isomorphic to the given ones. -/
def selfCell (f : Q.pieces piece c ⟶ Q.pieces piece e) :
    (readHom (hs.memberValues_fam c) (hs.memberValues_fam e)).obj
        (((V.extend hd).val (hs.fam Q c) (hs.fam Q e)).obj ⟨f⟩) ⟶ (V.val c e).obj ⟨f⟩ :=
  unnumberCell (hs.flat_eq c) (hs.flat_eq e) (hs.memberValues_fam c) (hs.memberValues_fam e)
    (hs.leg_fam c) (hs.leg_fam e) V (lift_self hs hd f)
    (V.extendCell hd (X := hs.fam Q c) (Y := hs.fam Q e) f)

/-- The agreement is natural in classes of paths. -/
theorem selfCell_natural {f f' : Q.pieces piece c ⟶ Q.pieces piece e}
    (γ : Path.Homotopic.Quotient f f') :
    (readHom (hs.memberValues_fam c) (hs.memberValues_fam e)).map
        (((V.extend hd).val (hs.fam Q c) (hs.fam Q e)).map (X := ⟨f⟩) (Y := ⟨f'⟩) γ) ≫
        V.selfCell hs hd f' =
      V.selfCell hs hd f ≫ (V.val c e).map (X := ⟨f⟩) (Y := ⟨f'⟩) γ :=
  unnumberCell_natural (hs.flat_eq c) (hs.flat_eq e) (hs.memberValues_fam c)
    (hs.memberValues_fam e) (hs.leg_fam c) (hs.leg_fam e) V (hd.lift (X := hs.fam Q c)
      (Y := hs.fam Q e)) (lift_self hs hd)
    (((V.extend hd).val (hs.fam Q c) (hs.fam Q e)).map (X := ⟨f⟩) (Y := ⟨f'⟩) γ)
    (V.extendCell hd (X := hs.fam Q c) (Y := hs.fam Q e) f)
    (V.extendCell hd (X := hs.fam Q c) (Y := hs.fam Q e) f') γ
    fun x => V.extend_map_spec hd (X := hs.fam Q c) (Y := hs.fam Q e) γ x

/-- The agreement is compatible with composition. -/
theorem selfCell_comp (f : Q.pieces piece b ⟶ Q.pieces piece c)
    (g : Q.pieces piece c ⟶ Q.pieces piece e) :
    (readHom (hs.memberValues_fam b) (hs.memberValues_fam e)).map
          ((V.extend hd).comp (X := hs.fam Q b) (Y := hs.fam Q c) (Z := hs.fam Q e) f g) ≫
        eqToHom (readHom_comp _ (hs.memberValues_fam c) _ _ _) ≫
        hcomp (V.selfCell hs hd f) (V.selfCell hs hd g) =
      V.selfCell hs hd (f ≫ g) ≫ V.comp f g (f ≫ g) rfl :=
  unnumberCell_comp (hs.flat_eq b) (hs.flat_eq c) (hs.flat_eq e) (hs.memberValues_fam b)
    (hs.memberValues_fam c) (hs.memberValues_fam e) (hs.leg_fam b)
    (hs.leg_fam c) (hs.leg_fam e) V f g (lift_self hs hd f) (lift_self hs hd g)
    (lift_self hs hd (f ≫ g)) (hd.lift_comp (X := hs.fam Q b) (Y := hs.fam Q c) (Z := hs.fam Q e)
      f g) ((V.extend hd).comp (X := hs.fam Q b) (Y := hs.fam Q c) (Z := hs.fam Q e) f g)
    (V.extendCell hd (X := hs.fam Q b) (Y := hs.fam Q c) f)
    (V.extendCell hd (X := hs.fam Q c) (Y := hs.fam Q e) g)
    (V.extendCell hd (X := hs.fam Q b) (Y := hs.fam Q e) (f ≫ g)) fun x =>
        V.extend_comp_spec hd (X := hs.fam Q b) (Y := hs.fam Q c) (Z := hs.fam Q e) f g x

end PiecesPseudo

end Agreement

end FactorizationHomology.Bridge

end
