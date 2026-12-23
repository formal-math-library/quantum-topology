/-
The left planar trace under whiskering and tensor products, and the back 2-spherical trace as a
left planar trace.
-/
import Canon.Lemmas.Bicategory.Semistrict.BackTraceLeft

/-!
# The back 2-spherical trace as a left planar trace

The back 2-spherical trace of a 2-endomorphism `α` of `f : A ⟶ X` is defined as the right planar
trace of `e_X ∘ (α ⊠ X#)`.  It is also the left planar trace of `(α ⊠ A#) ∘ i_{A#}` (Douglas and
Reutter, Proposition 2.2.9).

The left planar trace of `p ◁ δ` is the right planar trace of that of `δ`, whiskered with the
chosen adjoint of `p`, and it commutes with the tensor product by an object.  The chosen adjoint
of `i_{A#}` is `e_A`, so the left planar trace of `(α ⊠ A#) ∘ i_{A#}` is the back trace of the left
planar trace of `α`, which is the back trace of `α`.

## Main results

* `leftTrace_whiskerLeft_eq_rightTrace`: the left planar trace of a whiskered 2-endomorphism.
* `leftTrace_tensorRight`, `leftTrace_tensorLeft`: the left planar trace of a tensor product.
* `backTrace_eq_leftTrace`: the back 2-spherical trace as a left planar trace.
-/

open CategoryTheory Bicategory Bicategory.SemistrictMonoidal

namespace Checks.CircularTraces

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]

/-- The loop of a 2-endomorphism `α` of `f` around a 2-morphism `η` from the identity to
`f ≫ g` and a 2-morphism `ε` from `f ≫ g` to the identity: the 2-endomorphism
`η ≫ α ▷ g ≫ ε` of the identity. -/
def loopLeft {a b : B} {f : a ⟶ b} {g : b ⟶ a} (η : 𝟙 a ⟶ f ≫ g) (ε : f ≫ g ⟶ 𝟙 a)
    (α : f ⟶ f) : 𝟙 a ⟶ 𝟙 a :=
  η ≫ α ▷ g ≫ ε

/-- The loop of `p ◁ δ` around the composite of two loops is the loop of the loop of `δ`,
whiskered with `p`. -/
theorem loopLeft_whiskerLeft {a b c : B} {p : a ⟶ b} {p' : b ⟶ a} {q : b ⟶ c} {q' : c ⟶ b}
    (ηp : 𝟙 a ⟶ p ≫ p') (εp : p ≫ p' ⟶ 𝟙 a) (ηq : 𝟙 b ⟶ q ≫ q') (εq : q ≫ q' ⟶ 𝟙 b)
    (δ : q ⟶ q) :
    loopLeft (ηp ⊗≫ p ◁ ηq ▷ p' ⊗≫ 𝟙 ((p ≫ q) ≫ q' ≫ p'))
        (𝟙 ((p ≫ q) ≫ q' ≫ p') ⊗≫ p ◁ εq ▷ p' ⊗≫ εp) (p ◁ δ) =
      loopLeft ηp εp ((ρ_ p).inv ≫ p ◁ loopLeft ηq εq δ ≫ (ρ_ p).hom) := by
  dsimp only [loopLeft]
  bicategory

/-- The loop does not change when the 1-morphism `g` is replaced by an equal one. -/
theorem loopLeft_eqToHom {a b : B} {f : a ⟶ b} {g g' : b ⟶ a} (h : g' = g)
    (η : 𝟙 a ⟶ f ≫ g) (ε : f ≫ g ⟶ 𝟙 a) (α : f ⟶ f) :
    loopLeft (η ≫ eqToHom (congrArg (f ≫ ·) h.symm)) (eqToHom (congrArg (f ≫ ·) h) ≫ ε) α =
      loopLeft η ε α := by
  subst h
  simp [loopLeft]

/-- The counit of a composite adjunction, with the left adjoints replaced by equal
1-morphisms. -/
theorem compCounit_eqToHom {a b c : B} {p₂ p : a ⟶ b} {p' : b ⟶ a} {q₂ q : b ⟶ c} {q' : c ⟶ b}
    (hp : p = p₂) (hq : q = q₂) (u : p₂ ≫ p' ⟶ 𝟙 a) (v : q₂ ≫ q' ⟶ 𝟙 b) :
    (𝟙 ((p₂ ≫ q₂) ≫ q' ≫ p') ⊗≫ p₂ ◁ v ▷ p' ⊗≫ u) =
      eqToHom (by rw [hp, hq]) ≫ (𝟙 ((p ≫ q) ≫ q' ≫ p') ⊗≫
        p ◁ (eqToHom (congrArg (· ≫ q') hq) ≫ v) ▷ p' ⊗≫ (eqToHom (congrArg (· ≫ p') hp) ≫ u)) := by
  subst hp hq
  simp

section Planar

variable (P : Bicategory.PlanarPivotal B)

/-- The counit of the adjunction `dual f ⊣ f`. -/
def counitL {a b : B} (f : a ⟶ b) : f ≫ P.dual f ⟶ 𝟙 a :=
  eqToHom (congrArg (· ≫ P.dual f) (P.dual_dual f).symm) ≫ (P.adj (P.dual f)).counit

/-- The left planar trace is the loop of the unit of `f ⊣ dual f` and the counit of
`dual f ⊣ f`. -/
theorem leftTrace_eq_loopLeft {a b : B} {f : a ⟶ b} (α : f ⟶ f) :
    P.leftTrace α = loopLeft (P.adj f).unit (counitL P f) α :=
  rfl

/-- The chosen unit of a composite 1-morphism. -/
theorem adj_comp_unit {a b c : B} (p : a ⟶ b) (q : b ⟶ c) :
    (P.adj (p ≫ q)).unit =
      ((P.adj p).unit ⊗≫ p ◁ (P.adj q).unit ▷ P.dual p ⊗≫
        𝟙 ((p ≫ q) ≫ P.dual q ≫ P.dual p)) ≫
        eqToHom (congrArg ((p ≫ q) ≫ ·) (P.dual_comp p q).symm) := by
  have h := P.unit_comp p q
  rw [← cancel_mono (eqToHom (congrArg ((p ≫ q) ≫ ·) (P.dual_comp p q))), h]
  simp [Bicategory.Adjunction.comp]

/-- The counit of `dual (p ≫ q) ⊣ p ≫ q`. -/
theorem counitL_comp {a b c : B} (p : a ⟶ b) (q : b ⟶ c) :
    counitL P (p ≫ q) = eqToHom (congrArg ((p ≫ q) ≫ ·) (P.dual_comp p q)) ≫
      (𝟙 ((p ≫ q) ≫ P.dual q ≫ P.dual p) ⊗≫ p ◁ counitL P q ▷ P.dual p ⊗≫ counitL P p) := by
  have h1 := P.counit_comp (P.dual q) (P.dual p)
  have h2 : (P.adj (P.dual q ≫ P.dual p)).counit =
      eqToHom (congrArg (· ≫ (P.dual q ≫ P.dual p)) (P.dual_comp (P.dual q) (P.dual p))) ≫
        ((P.adj (P.dual q)).comp (P.adj (P.dual p))).counit := by
    rw [← h1]
    simp
  have h3 : ((P.adj (P.dual q)).comp (P.adj (P.dual p))).counit =
      (𝟙 ((P.dual (P.dual p) ≫ P.dual (P.dual q)) ≫ P.dual q ≫ P.dual p) ⊗≫
        P.dual (P.dual p) ◁ (P.adj (P.dual q)).counit ▷ P.dual p ⊗≫
          (P.adj (P.dual p)).counit) := by
    simp [Bicategory.Adjunction.comp]
  rw [counitL, P.adj_counit_congr (P.dual_comp p q), h2, h3,
    compCounit_eqToHom (P.dual_dual p).symm (P.dual_dual q).symm]
  simp only [counitL, eqToHom_trans_assoc]

/-- The left planar trace of a 2-endomorphism `δ` of `q`, whiskered with `p`, over the
composite `p ≫ q` is the trace over `p` of the left planar trace of `δ`, whiskered with `p`. -/
theorem leftTrace_whiskerLeft {a b c : B} (p : a ⟶ b) {q : b ⟶ c} (δ : q ⟶ q) :
    P.leftTrace (p ◁ δ) = P.leftTrace ((ρ_ p).inv ≫ p ◁ P.leftTrace δ ≫ (ρ_ p).hom) := by
  rw [leftTrace_eq_loopLeft, adj_comp_unit, counitL_comp,
    loopLeft_eqToHom (P.dual_comp p q), loopLeft_whiskerLeft, ← leftTrace_eq_loopLeft,
    ← leftTrace_eq_loopLeft]

/-- The right planar trace of a 2-endomorphism of `dual p`, as a loop on the left of `p`. -/
theorem rightTrace_dual {a b : B} (p : a ⟶ b) (β : P.dual p ⟶ P.dual p) :
    P.rightTrace β = (P.adj p).unit ≫ p ◁ β ≫ counitL P p := by
  rw [Bicategory.PlanarPivotal.rightTrace, P.adj_unit_congr (P.dual_dual p),
    Bicategory.whiskerLeft_congr (P.dual_dual p), counitL]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- The left planar trace of `p ◁ δ` is the right planar trace of the left planar trace of `δ`,
whiskered with the chosen adjoint of `p`. -/
theorem leftTrace_whiskerLeft_eq_rightTrace {a b c : B} (p : a ⟶ b) {q : b ⟶ c} (δ : q ⟶ q) :
    P.leftTrace (p ◁ δ) =
      P.rightTrace ((λ_ (P.dual p)).inv ≫ P.leftTrace δ ▷ P.dual p ≫ (λ_ (P.dual p)).hom) := by
  rw [leftTrace_whiskerLeft, rightTrace_dual, leftTrace_eq_loopLeft, loopLeft]
  congr 1
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  bicategory

end Planar

section Tensor

variable [Bicategory.Strict B] {M : SemistrictMonoidal B} (P : M.PlanarPivotal)

/-- The chosen unit of `f ⊠ A` is the chosen unit of `f` tensored with `A`. -/
theorem unit_tensorRight (A : B) {X Y : B} (f : X ⟶ Y) :
    (P.adj ((M.tensorRight A).obj f)).unit =
      eqToHom (M.tensorRight_id A X).symm ≫ (M.tensorRight A).map (P.adj f).unit ≫
        eqToHom ((M.tensorRight_comp A f (P.dual f)).trans
          (congrArg ((M.tensorRight A).obj f ≫ ·) (P.dual_tensorRight A f).symm)) := by
  have h1 := P.unit_tensorRight A f
  rw [← cancel_mono (eqToHom (congrArg ((M.tensorRight A).obj f ≫ ·)
    (P.dual_tensorRight A f))), h1]
  simp

/-- The counit of `dual (f ⊠ A) ⊣ f ⊠ A` is the counit of `dual f ⊣ f` tensored with `A`. -/
theorem counitL_tensorRight (A : B) {X Y : B} (f : X ⟶ Y) :
    counitL P.toPlanarPivotal ((M.tensorRight A).obj f) =
      eqToHom ((M.tensorRight_comp A f (P.dual f)).trans
          (congrArg ((M.tensorRight A).obj f ≫ ·) (P.dual_tensorRight A f).symm)).symm ≫
        (M.tensorRight A).map (counitL P.toPlanarPivotal f) ≫
          eqToHom (M.tensorRight_id A X) := by
  have h1 := P.counit_tensorRight A (P.dual f)
  have h2 : (P.adj (P.dual f)).counit =
      eqToHom (congrArg (· ≫ P.dual f) (P.dual_dual f)) ≫ counitL P.toPlanarPivotal f := by
    simp [counitL]
  have h3 : (P.adj ((M.tensorRight A).obj (P.dual f))).counit =
      eqToHom (congrArg (· ≫ _) (P.dual_tensorRight A (P.dual f))) ≫
        (eqToHom (M.tensorRight_comp A (P.dual (P.dual f)) (P.dual f)).symm ≫
          (M.tensorRight A).map (P.adj (P.dual f)).counit ≫ eqToHom (M.tensorRight_id A X)) := by
    rw [← h1]
    simp
  rw [counitL, P.adj_counit_congr (P.dual_tensorRight A f), h3, h2, Functor.map_comp, eqToHom_map]
  simp only [Category.assoc, eqToHom_trans_assoc]

/-- The left planar trace of `α ⊠ A` is the left planar trace of `α`, tensored with `A`. -/
theorem leftTrace_tensorRight (A : B) {X Y : B} {f : X ⟶ Y} (α : f ⟶ f) :
    P.leftTrace ((M.tensorRight A).map α) =
      eqToHom (M.tensorRight_id A X).symm ≫ (M.tensorRight A).map (P.leftTrace α) ≫
        eqToHom (M.tensorRight_id A X) := by
  rw [leftTrace_eq_loopLeft, unit_tensorRight, counitL_tensorRight, leftTrace_eq_loopLeft,
    loopLeft, loopLeft, whiskerRight_congr (P.dual_tensorRight A f), Functor.map_comp,
    Functor.map_comp, M.tensorRight_whiskerRight]
  simp only [Category.assoc, eqToHom_trans_assoc]

/-- The chosen unit of `A ⊠ f` is the chosen unit of `f` tensored with `A`. -/
theorem unit_tensorLeft (A : B) {X Y : B} (f : X ⟶ Y) :
    (P.adj ((M.tensorLeft A).obj f)).unit =
      eqToHom (M.tensorLeft_id A X).symm ≫ (M.tensorLeft A).map (P.adj f).unit ≫
        eqToHom ((M.tensorLeft_comp A f (P.dual f)).trans
          (congrArg ((M.tensorLeft A).obj f ≫ ·) (P.dual_tensorLeft A f).symm)) := by
  have h1 := P.unit_tensorLeft A f
  rw [← cancel_mono (eqToHom (congrArg ((M.tensorLeft A).obj f ≫ ·)
    (P.dual_tensorLeft A f))), h1]
  simp

/-- The counit of `dual (A ⊠ f) ⊣ A ⊠ f` is the counit of `dual f ⊣ f` tensored with `A`. -/
theorem counitL_tensorLeft (A : B) {X Y : B} (f : X ⟶ Y) :
    counitL P.toPlanarPivotal ((M.tensorLeft A).obj f) =
      eqToHom ((M.tensorLeft_comp A f (P.dual f)).trans
          (congrArg ((M.tensorLeft A).obj f ≫ ·) (P.dual_tensorLeft A f).symm)).symm ≫
        (M.tensorLeft A).map (counitL P.toPlanarPivotal f) ≫ eqToHom (M.tensorLeft_id A X) := by
  have h1 := P.counit_tensorLeft A (P.dual f)
  have h2 : (P.adj (P.dual f)).counit =
      eqToHom (congrArg (· ≫ P.dual f) (P.dual_dual f)) ≫ counitL P.toPlanarPivotal f := by
    simp [counitL]
  have h3 : (P.adj ((M.tensorLeft A).obj (P.dual f))).counit =
      eqToHom (congrArg (· ≫ _) (P.dual_tensorLeft A (P.dual f))) ≫
        (eqToHom (M.tensorLeft_comp A (P.dual (P.dual f)) (P.dual f)).symm ≫
          (M.tensorLeft A).map (P.adj (P.dual f)).counit ≫ eqToHom (M.tensorLeft_id A X)) := by
    rw [← h1]
    simp
  rw [counitL, P.adj_counit_congr (P.dual_tensorLeft A f), h3, h2, Functor.map_comp, eqToHom_map]
  simp only [Category.assoc, eqToHom_trans_assoc]

/-- The left planar trace of `A ⊠ α` is the left planar trace of `α`, tensored with `A`. -/
theorem leftTrace_tensorLeft (A : B) {X Y : B} {f : X ⟶ Y} (α : f ⟶ f) :
    P.leftTrace ((M.tensorLeft A).map α) =
      eqToHom (M.tensorLeft_id A X).symm ≫ (M.tensorLeft A).map (P.leftTrace α) ≫
        eqToHom (M.tensorLeft_id A X) := by
  rw [leftTrace_eq_loopLeft, unit_tensorLeft, counitL_tensorLeft, leftTrace_eq_loopLeft,
    loopLeft, loopLeft, whiskerRight_congr (P.dual_tensorLeft A f), Functor.map_comp,
    Functor.map_comp, M.tensorLeft_whiskerRight]
  simp only [Category.assoc, eqToHom_trans_assoc]

/-- For an object `D` and a 1-morphism `i` into `A ⊠ D` with chosen adjoint `e`, the left planar
trace of `i ◁ (α ⊠ D)` is the right planar trace of `(tr_L α ⊠ D) ▷ e`. -/
theorem leftTrace_whiskerLeft_tensorRight (D : B) {A X Y : B} {f : A ⟶ X} (α : f ⟶ f)
    {e : M.tensorObj A D ⟶ Y} {i : Y ⟶ M.tensorObj A D} (h : P.dual i = e) :
    P.leftTrace (i ◁ (M.tensorRight D).map α) =
      P.rightTrace ((M.tensorRight D).map (P.leftTrace α) ▷ e) := by
  subst h
  rw [leftTrace_whiskerLeft_eq_rightTrace, leftTrace_tensorRight]
  simp only [Bicategory.Strict.leftUnitor_eqToIso, eqToIso.hom, eqToIso.inv, comp_whiskerRight,
    eqToHom_whiskerRight, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  exact Bicategory.PlanarPivotal.rightTrace_conj P.toPlanarPivotal _ _

/-- For an object `D` and a 1-morphism `i` into `D ⊠ A` with chosen adjoint `e`, the left planar
trace of `i ◁ (D ⊠ α)` is the right planar trace of `(D ⊠ tr_L α) ▷ e`. -/
theorem leftTrace_whiskerLeft_tensorLeft (D : B) {A X Y : B} {f : A ⟶ X} (α : f ⟶ f)
    {e : M.tensorObj D A ⟶ Y} {i : Y ⟶ M.tensorObj D A} (h : P.dual i = e) :
    P.leftTrace (i ◁ (M.tensorLeft D).map α) =
      P.rightTrace ((M.tensorLeft D).map (P.leftTrace α) ▷ e) := by
  subst h
  rw [leftTrace_whiskerLeft_eq_rightTrace, leftTrace_tensorLeft]
  simp only [Bicategory.Strict.leftUnitor_eqToIso, eqToIso.hom, eqToIso.inv, comp_whiskerRight,
    eqToHom_whiskerRight, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  exact Bicategory.PlanarPivotal.rightTrace_conj P.toPlanarPivotal _ _

/-- The back 2-spherical trace of a 2-endomorphism `α` of `f : A ⟶ X` is the left planar trace
of `(α ⊠ A#) ∘ i_{A#}`. -/
theorem backTrace_eq_leftTrace {P : M.PlanarPivotal} (V : Pivotal P) {A X : B} {f : A ⟶ X}
    (α : f ⟶ f) :
    V.backTrace α = P.leftTrace ((V.coev (V.dualObj A) ≫
      eqToHom (congrArg (fun Z => M.tensorObj Z (V.dualObj A)) (V.dualObj_dualObj A))) ◁
        (M.tensorRight (V.dualObj A)).map α) := by
  rw [leftTrace_whiskerLeft_tensorRight P _ α
    ((congrArg P.dual (V.dual_ev A)).symm.trans (P.dual_dual (V.ev A)))]
  exact (V.backTrace_leftTrace α).symm

end Tensor

end Checks.CircularTraces
