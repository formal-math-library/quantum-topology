/-
Elimination of a cancelling pair in a complex of length at most three.
-/
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.Single

/-!
# Elimination in short complexes

An object that is split into two summands by explicit inclusions and projections
(`BarNatan.TwoSummands`) lets a summand be cancelled against a neighbouring chain object.  The
results are stated for complexes of any shape, concentrated in at most three consecutive
degrees.

* `BarNatan.nonempty_homotopyEquiv_single_of_middle`: a retraction of the middle degree, with a
  contraction of what is left, gives a homotopy equivalence with a complex in one degree.
* `BarNatan.TwoSummands.nonempty_homotopyEquiv_single_inl`: a differential that is the inclusion
  of a summand leaves the other summand.
* `BarNatan.TwoSummands.nonempty_homotopyEquiv_single_snd`: a differential that is the
  projection to a summand leaves the other summand.
* `BarNatan.TwoSummands.nonempty_homotopyEquiv_single_square`: in a square, a corner that the
  first edge enters as a summand and that a one-sided inverse of the second edge completes
  cancels with both ends and leaves the opposite corner.
-/

open CategoryTheory Limits

namespace BarNatan

universe v u v' u'

variable {V : Type u} [Category.{v} V] [Preadditive V]

/-- An object `B` is the direct sum of `A` and `A'` by the inclusions `inl`, `inr` and the
projections `fst`, `snd`. -/
structure TwoSummands (B A A' : V) where
  /-- The inclusion of the first summand. -/
  inl : A ⟶ B
  /-- The inclusion of the second summand. -/
  inr : A' ⟶ B
  /-- The projection to the first summand. -/
  fst : B ⟶ A
  /-- The projection to the second summand. -/
  snd : B ⟶ A'
  inl_fst : inl ≫ fst = 𝟙 A
  inl_snd : inl ≫ snd = 0
  inr_fst : inr ≫ fst = 0
  inr_snd : inr ≫ snd = 𝟙 A'
  total : fst ≫ inl + snd ≫ inr = 𝟙 B

namespace TwoSummands

variable {B A A' : V}

/-- An additive functor carries a splitting into two summands to one. -/
@[simps]
def map {W : Type u'} [Category.{v'} W] [Preadditive W] (T : TwoSummands B A A') (G : V ⥤ W)
    [G.Additive] : TwoSummands (G.obj B) (G.obj A) (G.obj A') where
  inl := G.map T.inl
  inr := G.map T.inr
  fst := G.map T.fst
  snd := G.map T.snd
  inl_fst := by rw [← G.map_comp, T.inl_fst, G.map_id]
  inl_snd := by rw [← G.map_comp, T.inl_snd, G.map_zero]
  inr_fst := by rw [← G.map_comp, T.inr_fst, G.map_zero]
  inr_snd := by rw [← G.map_comp, T.inr_snd, G.map_id]
  total := by rw [← G.map_comp, ← G.map_comp, ← G.map_add, T.total, G.map_id]

/-- A splitting is carried along isomorphisms of the object and of its summands. -/
@[simps]
def ofIso (T : TwoSummands B A A') {B₁ A₁ A₁' : V} (e : B ≅ B₁) (a : A ≅ A₁) (a' : A' ≅ A₁') :
    TwoSummands B₁ A₁ A₁' where
  inl := a.inv ≫ T.inl ≫ e.hom
  inr := a'.inv ≫ T.inr ≫ e.hom
  fst := e.inv ≫ T.fst ≫ a.hom
  snd := e.inv ≫ T.snd ≫ a'.hom
  inl_fst := by simp [reassoc_of% T.inl_fst]
  inl_snd := by simp [reassoc_of% T.inl_snd]
  inr_fst := by simp [reassoc_of% T.inr_fst]
  inr_snd := by simp [reassoc_of% T.inr_snd]
  total := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    simp only [← Category.assoc, ← Preadditive.add_comp]
    simp only [Category.assoc, ← Preadditive.comp_add, reassoc_of% T.total, Iso.inv_hom_id]

/-- The inclusion of the first summand may be replaced by any right inverse of the projection
to it. -/
@[simps]
def withInl (T : TwoSummands B A A') (s : A ⟶ B) (h : s ≫ T.fst = 𝟙 A) :
    TwoSummands B A A' where
  inl := s
  inr := T.inr
  fst := T.fst
  snd := T.snd - T.fst ≫ s ≫ T.snd
  inl_fst := h
  inl_snd := by rw [Preadditive.comp_sub, reassoc_of% h, sub_self]
  inr_fst := T.inr_fst
  inr_snd := by rw [Preadditive.comp_sub, reassoc_of% T.inr_fst, zero_comp, sub_zero, T.inr_snd]
  total := by
    have e : T.fst ≫ s =
        T.fst ≫ T.inl + T.fst ≫ s ≫ T.snd ≫ T.inr := by
      conv_lhs => rw [← Category.comp_id s, ← T.total]
      rw [Preadditive.comp_add, Preadditive.comp_add, reassoc_of% h]
    rw [Preadditive.sub_comp, Category.assoc, Category.assoc, e]
    conv_rhs => rw [← T.total]
    abel

/-- The projection to the second summand may be replaced by any left inverse of the inclusion
of it. -/
@[simps]
def withSnd (T : TwoSummands B A A') (t : B ⟶ A') (h : T.inr ≫ t = 𝟙 A') :
    TwoSummands B A A' where
  inl := T.inl - T.inl ≫ t ≫ T.inr
  inr := T.inr
  fst := T.fst
  snd := t
  inl_fst := by
    rw [Preadditive.sub_comp, Category.assoc, Category.assoc, T.inr_fst, comp_zero, comp_zero,
      sub_zero, T.inl_fst]
  inl_snd := by
    rw [Preadditive.sub_comp, Category.assoc, Category.assoc, h, Category.comp_id, sub_self]
  inr_fst := T.inr_fst
  inr_snd := h
  total := by
    have e : t ≫ T.inr = T.fst ≫ T.inl ≫ t ≫ T.inr + T.snd ≫ T.inr := by
      conv_lhs => rw [← Category.id_comp (t ≫ T.inr), ← T.total]
      rw [Preadditive.add_comp, Category.assoc, Category.assoc, reassoc_of% h]
    rw [Preadditive.comp_sub]
    conv_lhs => arg 2; rw [e]
    conv_rhs => rw [← T.total]
    abel

/-- Negating both maps of the first summand. -/
@[simps]
def negFirst (T : TwoSummands B A A') : TwoSummands B A A' where
  inl := -T.inl
  inr := T.inr
  fst := -T.fst
  snd := T.snd
  inl_fst := by simp [T.inl_fst]
  inl_snd := by simp [T.inl_snd]
  inr_fst := by simp [T.inr_fst]
  inr_snd := T.inr_snd
  total := by simpa using T.total

/-- The two summands exchanged. -/
@[simps]
def swap (T : TwoSummands B A A') : TwoSummands B A' A where
  inl := T.inr
  inr := T.inl
  fst := T.snd
  snd := T.fst
  inl_fst := T.inr_snd
  inl_snd := T.inr_fst
  inr_fst := T.inl_snd
  inr_snd := T.inl_fst
  total := (add_comm _ _).trans T.total

end TwoSummands

section Complex

variable [HasZeroObject V] {ι : Type*} [DecidableEq ι] {c : ComplexShape ι}
  {K : HomologicalComplex V c} {p q r : ι}

/-- A complex concentrated in three consecutive degrees `p → q → r` is homotopy equivalent to
`C` in degree `q`, when `C` is a retract of the middle chain object by maps that commute with
the differentials and the rest of the complex is contracted by `h₁` and `h₂`. -/
theorem nonempty_homotopyEquiv_single_of_middle (hpq : c.Rel p q) (hqr : c.Rel q r)
    (npq : p ≠ q) (nqr : q ≠ r) (npr : p ≠ r)
    (hK : ∀ i, i ≠ p → i ≠ q → i ≠ r → IsZero (K.X i)) {C : V} (F : C ⟶ K.X q) (G : K.X q ⟶ C)
    (h₁ : K.X q ⟶ K.X p) (h₂ : K.X r ⟶ K.X q) (hF : F ≫ K.d q r = 0) (hG : K.d p q ≫ G = 0)
    (hFG : F ≫ G = 𝟙 C) (hp : K.d p q ≫ h₁ = 𝟙 (K.X p)) (hr : h₂ ≫ K.d q r = 𝟙 (K.X r))
    (hq : h₁ ≫ K.d p q + K.d q r ≫ h₂ + G ≫ F = 𝟙 (K.X q)) :
    Nonempty (HomotopyEquiv K ((HomologicalComplex.single V c q).obj C)) := by
  let hom : K ⟶ (HomologicalComplex.single V c q).obj C :=
    HomologicalComplex.mkHomToSingle G fun i hi => by
      obtain rfl := (c.prev_eq' hi).symm.trans (c.prev_eq' hpq)
      exact hG
  let inv : (HomologicalComplex.single V c q).obj C ⟶ K :=
    HomologicalComplex.mkHomFromSingle F fun i hi => by
      obtain rfl := (c.next_eq' hi).symm.trans (c.next_eq' hqr)
      exact hF
  let h : ∀ i j, K.X i ⟶ K.X j := fun i j =>
    if e : i = q ∧ j = p then (K.XIsoOfEq e.1).hom ≫ h₁ ≫ (K.XIsoOfEq e.2).inv
    else if e : i = r ∧ j = q then (K.XIsoOfEq e.1).hom ≫ h₂ ≫ (K.XIsoOfEq e.2).inv
    else 0
  have hzero : ∀ i j, ¬c.Rel j i → h i j = 0 := fun i j hn => by
    simp only [h]
    split_ifs with e e'
    · exact absurd (e.1 ▸ e.2 ▸ hpq) hn
    · exact absurd (e'.1 ▸ e'.2 ▸ hqr) hn
    · rfl
  have hqp : h q p = h₁ := by simp [h]
  have hrq : h r q = h₂ := by simp [h, nqr.symm]
  have hp_out : ∀ j, h p j = 0 := fun j => by simp [h, npq, npr]
  have hin_r : ∀ i, h i r = 0 := fun i => by simp [h, npr.symm, nqr.symm]
  have key : 𝟙 K - hom ≫ inv = Homotopy.nullHomotopicMap h := by
    refine HomologicalComplex.hom_ext _ _ fun i => ?_
    rw [HomologicalComplex.sub_f_apply, HomologicalComplex.id_f, HomologicalComplex.comp_f]
    change _ = dNext i h + prevD i h
    by_cases hiq : i = q
    · subst hiq
      rw [dNext_eq h hqr, prevD_eq h hpq, hqp, hrq, sub_eq_iff_eq_add, ← hq]
      simp only [hom, inv, HomologicalComplex.mkHomToSingle_f,
        HomologicalComplex.mkHomFromSingle_f]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      abel
    · have hz : hom.f i ≫ inv.f i = 0 := by
        have : hom.f i = 0 := by
          simp [hom, HomologicalComplex.mkHomToSingle, hiq]
        rw [this, zero_comp]
      rw [hz, sub_zero]
      by_cases hip : i = p
      · subst i
        rw [dNext_eq h hpq, hqp, hp]
        have : prevD p h = 0 := by
          change h p (c.prev p) ≫ K.d (c.prev p) p = 0
          rw [hp_out, zero_comp]
        rw [this, add_zero]
      · by_cases hir : i = r
        · subst i
          rw [prevD_eq h hqr, hrq, hr]
          have : dNext r h = 0 := by
            change K.d r (c.next r) ≫ h (c.next r) r = 0
            rw [hin_r, comp_zero]
          rw [this, zero_add]
        · exact (hK i hip hiq hir).eq_of_src _ _
  refine ⟨⟨hom, inv, ?_, Homotopy.ofEq ?_⟩⟩
  · refine ((Homotopy.equivSubZero).symm ?_).symm
    exact (Homotopy.ofEq key).trans (Homotopy.nullHomotopy h hzero)
  · refine HomologicalComplex.hom_ext _ _ fun i => ?_
    by_cases hiq : i = q
    · subst hiq
      simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, hom, inv,
        HomologicalComplex.mkHomToSingle_f, HomologicalComplex.mkHomFromSingle_f,
        Category.assoc, reassoc_of% hFG, Iso.hom_inv_id]
    · exact (HomologicalComplex.isZero_single_obj_X c q C i hiq).eq_of_src _ _

namespace TwoSummands

/-- A complex in two degrees whose differential is the inclusion of a summand is homotopy
equivalent to the other summand in the upper degree. -/
theorem nonempty_homotopyEquiv_single_inl (hpq : c.Rel p q) (hqr : c.Rel q r)
    (npq : p ≠ q) (nqr : q ≠ r) (npr : p ≠ r) (hK : ∀ i, i ≠ p → i ≠ q → IsZero (K.X i))
    {A' : V} (T : TwoSummands (K.X q) (K.X p) A') (hd : K.d p q = T.inl) :
    Nonempty (HomotopyEquiv K ((HomologicalComplex.single V c q).obj A')) := by
  have hz : IsZero (K.X r) := hK r npr.symm nqr.symm
  refine nonempty_homotopyEquiv_single_of_middle hpq hqr npq nqr npr
    (fun i hp hq _ => hK i hp hq) T.inr T.snd T.fst 0 (hz.eq_of_tgt _ _) ?_ T.inr_snd ?_
    (hz.eq_of_src _ _) ?_
  · rw [hd, T.inl_snd]
  · rw [hd, T.inl_fst]
  · rw [comp_zero, add_zero, hd, T.total]

/-- A complex in two degrees whose differential is the projection to a summand is homotopy
equivalent to the other summand in the lower degree. -/
theorem nonempty_homotopyEquiv_single_snd (hpq : c.Rel p q) (hqr : c.Rel q r)
    (npq : p ≠ q) (nqr : q ≠ r) (npr : p ≠ r) (hK : ∀ i, i ≠ q → i ≠ r → IsZero (K.X i))
    {A : V} (T : TwoSummands (K.X q) A (K.X r)) (hd : K.d q r = T.snd) :
    Nonempty (HomotopyEquiv K ((HomologicalComplex.single V c q).obj A)) := by
  have hz : IsZero (K.X p) := hK p npq npr
  refine nonempty_homotopyEquiv_single_of_middle hpq hqr npq nqr npr
    (fun i _ hq hr => hK i hq hr) T.inl T.fst 0 T.inr ?_ (hz.eq_of_src _ _) T.inl_fst
    (hz.eq_of_src _ _) ?_ ?_
  · rw [hd, T.inl_snd]
  · rw [hd, T.inr_snd]
  · rw [zero_comp, zero_add, hd, add_comm, T.total]

/-- A square `A → C ⊕ B → A'` is homotopy equivalent to `C` in the middle degree when the edge
`A → B` is the inclusion of a summand of `B` and the edge `B → A'` is invertible on the other
summand. -/
theorem nonempty_homotopyEquiv_single_square (hpq : c.Rel p q) (hqr : c.Rel q r)
    (npq : p ≠ q) (nqr : q ≠ r) (npr : p ≠ r)
    (hK : ∀ i, i ≠ p → i ≠ q → i ≠ r → IsZero (K.X i)) {C B A' : V}
    (T : TwoSummands (K.X q) C B) (W : TwoSummands B (K.X p) A')
    (hs : K.d p q ≫ T.snd = W.inl) (φ : A' ≅ K.X r) (ht : W.inr ≫ T.inr ≫ K.d q r = φ.hom) :
    Nonempty (HomotopyEquiv K ((HomologicalComplex.single V c q).obj C)) := by
  have hdq : K.d p q = (K.d p q ≫ T.fst) ≫ T.inl + W.inl ≫ T.inr := by
    conv_lhs => rw [← Category.comp_id (K.d p q), ← T.total]
    rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc (g := T.snd), hs]
  have hdd : (K.d p q ≫ T.fst) ≫ (T.inl ≫ K.d q r) + W.inl ≫ (T.inr ≫ K.d q r) = 0 := by
    have := K.d_comp_d p q r
    rw [hdq, Preadditive.add_comp] at this
    simpa only [Category.assoc] using this
  refine nonempty_homotopyEquiv_single_of_middle hpq hqr npq nqr npr hK
    (T.inl - (T.inl ≫ K.d q r) ≫ φ.inv ≫ W.inr ≫ T.inr)
    (T.fst - T.snd ≫ W.fst ≫ K.d p q ≫ T.fst) (T.snd ≫ W.fst)
    (φ.inv ≫ W.inr ≫ T.inr) ?_ ?_ ?_ ?_ ?_ ?_
  · simp [ht]
  · rw [Preadditive.comp_sub, reassoc_of% hs, reassoc_of% W.inl_fst, sub_self]
  · simp [T.inl_fst, T.inr_fst, reassoc_of% T.inl_snd, reassoc_of% T.inr_snd,
      reassoc_of% W.inr_fst]
  · rw [reassoc_of% hs, W.inl_fst]
  · simp [ht]
  · have e : K.d q r = T.fst ≫ (T.inl ≫ K.d q r) + T.snd ≫ (T.inr ≫ K.d q r) := by
      conv_lhs => rw [← Category.id_comp (K.d q r), ← T.total]
      simp only [Preadditive.add_comp, Category.assoc]
    have hneg : W.inl ≫ T.inr ≫ K.d q r = -((K.d p q ≫ T.fst) ≫ (T.inl ≫ K.d q r)) :=
      eq_neg_of_add_eq_zero_right hdd
    have ht' := Eq.symm ht
    generalize hb : T.inl ≫ K.d q r = b at e hdd hneg ⊢
    generalize hτ : T.inr ≫ K.d q r = τ at e hdd hneg ht' ⊢
    generalize ha : K.d p q ≫ T.fst = a at hdq hdd hneg ⊢
    have e1 : τ - W.fst ≫ W.inl ≫ τ = W.snd ≫ φ.hom := by
      rw [ht', sub_eq_iff_eq_add']
      conv_lhs => rw [← Category.id_comp τ, ← W.total]
      rw [Preadditive.add_comp, Category.assoc, Category.assoc]
    have e2 : (τ + W.fst ≫ a ≫ b) ≫ φ.inv ≫ W.inr = 𝟙 B - W.fst ≫ W.inl := by
      rw [hneg, Preadditive.comp_neg, sub_neg_eq_add] at e1
      rw [e1, Category.assoc, Iso.hom_inv_id_assoc, eq_sub_iff_add_eq', W.total]
    have e3 : T.snd ≫ (W.fst ≫ W.inl + (τ + W.fst ≫ a ≫ b) ≫ φ.inv ≫ W.inr) ≫ T.inr =
        T.snd ≫ T.inr := by
      rw [e2, add_sub_cancel, Category.id_comp]
    rw [e, hdq]
    refine Eq.trans ?_ T.total
    rw [← e3]
    simp only [Preadditive.comp_add, Preadditive.add_comp, Preadditive.sub_comp,
      Preadditive.comp_sub, Category.assoc]
    abel

end TwoSummands

end Complex

end BarNatan
