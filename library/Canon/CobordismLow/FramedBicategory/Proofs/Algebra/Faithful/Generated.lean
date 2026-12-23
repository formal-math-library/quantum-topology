import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.Faithful.EvalTensor
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.Faithful.Forests

/-!
# Composites of circle operations are tensor products of connected composites

The composites of rotations, products, splittings, discs and exchanges of circles are closed under
legs in front, and those into the unit are values of forests. So when all morphisms between lists of
circles are such composites, all morphisms from circles to the unit are values of forests.

## Main definitions

* `CobordismLow.FramedFrobenius.Generated`: composites of operations of circles.

## Main results

* `CobordismLow.FramedFrobenius.Generated.lift`: they may act behind further legs.
* `CobordismLow.FramedFrobenius.Generated.exists_forest`: those into the unit are values of
  forests.
-/

open CategoryTheory MonoidalCategory Canon

namespace CobordismLow.FramedFrobenius

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- Composites of exchanges and of the operations applied to the first legs. -/
inductive Generated (F : FramedFrobenius C) :
    ∀ ps qs : List ℤ, (F.legsObj ps ⟶ F.legsObj qs) → Prop
  /-- Exchanges. -/
  | swaps {ps qs : List ℤ} {g} (hg : F.Swaps ps qs g) : Generated F ps qs g
  /-- A rotation. -/
  | spin (p n : ℤ) (ps : List ℤ) :
      Generated F (p :: ps) (p :: ps) (F.spin p n ▷ F.legsObj ps)
  /-- A product. -/
  | mul {p q s : ℤ} (h : p + q = s) (ps : List ℤ) :
      Generated F (p :: q :: ps) (s :: ps) ((α_ _ _ _).inv ≫ (F.mul h ▷ F.legsObj ps))
  /-- A splitting. -/
  | split {s i j p : ℤ} (h : i + j = 2) (h' : s + i = p) (ps : List ℤ) :
      Generated F (s :: ps) (p :: j :: ps)
        ((F.splitting h h' ▷ F.legsObj ps) ≫ (α_ _ _ _).hom)
  /-- A disc under a new leg. -/
  | one (ps : List ℤ) :
      Generated F ps (0 :: ps) ((λ_ (F.legsObj ps)).inv ≫ (F.one ▷ F.legsObj ps))
  /-- A disc over a leg. -/
  | counit (ps : List ℤ) :
      Generated F (2 :: ps) ps ((F.counit ▷ F.legsObj ps) ≫ (λ_ (F.legsObj ps)).hom)
  /-- One composite after another. -/
  | comp {ps qs rs : List ℤ} {g g'} (hg : Generated F ps qs g) (hg' : Generated F qs rs g') :
      Generated F ps rs (g ≫ g')

variable {F : FramedFrobenius C}

/-- A composite of operations behind one more leg is one. -/
theorem Generated.lift (r : ℤ) {ps qs : List ℤ} {g} (hg : F.Generated ps qs g) :
    F.Generated (r :: ps) (r :: qs) (F.X r ◁ g) := by
  induction hg with
  | swaps hg => exact .swaps (hg.lift r)
  | comp _ _ ih ih' => rw [MonoidalCategory.whiskerLeft_comp]; exact ih.comp ih'
  | spin p n ps =>
    have e : F.X r ◁ F.spin p n ▷ F.legsObj ps =
        tensorCrossing _ _ _ ≫ F.spin p n ▷ (F.X r ⊗ F.legsObj ps) ≫ tensorCrossing _ _ _ := by
      rw [← whiskerRight_tensorCrossing_assoc, tensorCrossing_tensorCrossing, Category.comp_id]
    exact e ▸ (Generated.swaps (.head r p ps)).comp
      ((Generated.spin p n (r :: ps)).comp (.swaps (.head p r ps)))
  | @mul p q s h ps =>
    have t := tensorCrossing_tensor_middle (F.X r) (F.X p) (F.X q) (F.legsObj ps)
    rw [← Iso.eq_comp_inv] at t
    have e : F.X r ◁ ((α_ _ _ _).inv ≫ F.mul h ▷ F.legsObj ps) =
        (tensorCrossing _ _ _ ≫ F.X p ◁ tensorCrossing _ _ _) ≫
          ((α_ _ _ _).inv ≫ F.mul h ▷ (F.X r ⊗ F.legsObj ps)) ≫ tensorCrossing _ _ _ := by
      rw [← cancel_epi (F.X r ◁ (α_ (F.X p) (F.X q) (F.legsObj ps)).hom),
        ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id_assoc]
      simp only [Category.assoc] at t ⊢
      rw [← reassoc_of% t, ← whiskerRight_tensorCrossing_assoc, tensorCrossing_tensorCrossing,
        Category.comp_id]
    exact e ▸ ((Generated.swaps (.head r p (q :: ps))).comp
      (.swaps ((Swaps.head r q ps).lift p))).comp
        ((Generated.mul h (r :: ps)).comp (.swaps (.head s r ps)))
  | @split s i j p h h' ps =>
    have t := tensorCrossing_tensor_left (F.X p) (F.X j) (F.X r) (F.legsObj ps)
    rw [Iso.inv_comp_eq] at t
    have e : F.X r ◁ (F.splitting h h' ▷ F.legsObj ps ≫ (α_ _ _ _).hom) =
        tensorCrossing _ _ _ ≫ (F.splitting h h' ▷ (F.X r ⊗ F.legsObj ps) ≫ (α_ _ _ _).hom) ≫
          F.X p ◁ tensorCrossing _ _ _ ≫ tensorCrossing _ _ _ := by
      rw [← cancel_mono (F.X r ◁ (α_ (F.X p) (F.X j) (F.legsObj ps)).inv)]
      simp only [Category.assoc]
      rw [← t, ← MonoidalCategory.whiskerLeft_comp, Category.assoc, Iso.hom_inv_id,
        Category.comp_id, ← whiskerRight_tensorCrossing_assoc, tensorCrossing_tensorCrossing,
        Category.comp_id]
    exact e ▸ (Generated.swaps (.head r s ps)).comp
      ((Generated.split h h' (r :: ps)).comp
        ((Generated.swaps ((Swaps.head j r ps).lift p)).comp (.swaps (.head p r (j :: ps)))))
  | one ps =>
    have e : F.X r ◁ ((λ_ (F.legsObj ps)).inv ≫ F.one ▷ F.legsObj ps) =
        ((λ_ (F.X r ⊗ F.legsObj ps)).inv ≫ F.one ▷ (F.X r ⊗ F.legsObj ps)) ≫
          tensorCrossing _ _ _ := by
      rw [← tensorCrossing_unit_middle]
      simp only [Category.assoc]
      rw [← whiskerRight_tensorCrossing_assoc, tensorCrossing_tensorCrossing, Category.comp_id,
        MonoidalCategory.whiskerLeft_comp]
    exact e ▸ (Generated.one (r :: ps)).comp (.swaps (.head 0 r ps))
  | counit ps =>
    have e : F.X r ◁ (F.counit ▷ F.legsObj ps ≫ (λ_ (F.legsObj ps)).hom) =
        tensorCrossing _ _ _ ≫ F.counit ▷ (F.X r ⊗ F.legsObj ps) ≫ (λ_ _).hom := by
      have t : tensorCrossing (F.X r) (𝟙_ C) (F.legsObj ps) ≫ (λ_ _).hom =
          F.X r ◁ (λ_ (F.legsObj ps)).hom := by
        rw [← cancel_epi (F.X r ◁ (λ_ (F.legsObj ps)).inv),
          reassoc_of% (tensorCrossing_unit_middle (F.X r) (F.legsObj ps)), Iso.inv_hom_id,
          ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id]
      rw [← whiskerRight_tensorCrossing_assoc, t, MonoidalCategory.whiskerLeft_comp]
    exact e ▸ (Generated.swaps (.head r 2 ps)).comp (.counit (r :: ps))

/-- A composite of operations before a tensor product of connected composites is one. -/
theorem Generated.comp_isEvalTensor {ps qs : List ℤ} {g} (hg : F.Generated ps qs g) :
    ∀ {f}, F.IsEvalTensor qs f → F.IsEvalTensor ps (g ≫ f) := by
  induction hg with
  | swaps hg => exact fun hf => hf.comp_swaps hg
  | spin p n ps => exact fun hf => hf.spin_head n
  | mul h ps => exact fun hf => by rw [Category.assoc]; exact hf.mul_head h
  | split h h' ps => exact fun hf => by rw [Category.assoc]; exact hf.split_head h h'
  | one ps => exact fun hf => by rw [Category.assoc]; exact hf.one_head
  | counit ps => exact fun hf => by rw [Category.assoc]; exact hf.counit_head
  | comp _ _ ih ih' => exact fun hf => by rw [Category.assoc]; exact ih (ih' hf)

/-- A composite of operations into the unit is a tensor product of connected composites. -/
theorem Generated.isEvalTensor {ps : List ℤ} {g} (hg : F.Generated ps [] g) :
    F.IsEvalTensor ps g := by
  simpa using hg.comp_isEvalTensor .nil

/-- A shuffle takes selected legs to the front. -/
theorem Shuffle.exists_mask {ps as bs : List ℤ} {u} (hu : F.Shuffle ps as bs u) :
    ∃ m : Fin ps.length → Bool, as = selected ps m ∧ bs = selected ps (not ∘ m) ∧
      u ≍ (F.extract ps m).hom := by
  induction hu with
  | nil => exact ⟨Fin.elim0, rfl, rfl, HEq.rfl⟩
  | @left p ps as bs u _ ih =>
    obtain ⟨m, rfl, rfl, hu⟩ := ih
    obtain rfl := eq_of_heq hu
    exact ⟨Fin.cons true m, rfl, rfl, HEq.rfl⟩
  | @right p ps as bs u _ ih =>
    obtain ⟨m, rfl, rfl, hu⟩ := ih
    obtain rfl := eq_of_heq hu
    exact ⟨Fin.cons false m, rfl, rfl, HEq.rfl⟩

/-- A tensor product of connected composites on no leg is a list of tori. -/
theorem IsEvalTensor.exists_tori {ps : List ℤ} {f} (hf : F.IsEvalTensor ps f) (h : ps = []) :
    ∃ l, f ≍ F.tori l := by
  induction hf with
  | nil => exact ⟨[], HEq.rfl⟩
  | @block ps as bs u φ ψ hu hφ hψ ih =>
    subst h
    cases hu
    obtain ⟨l, hl⟩ := ih rfl
    obtain rfl := eq_of_heq hl
    obtain ⟨⟨hs, t⟩, hx, rfl⟩ := hφ.exists_eval
    obtain ⟨a, rfl⟩ : ∃ a, hs = [a] := by
      refine List.length_eq_one_iff.1 ?_
      simp only [List.sum_nil, add_zero] at hx
      omega
    obtain rfl : t = Fin.elim0 := funext fun i => i.elim0
    refine ⟨a :: l, heq_of_eq ?_⟩
    simp only [tori, torus, legsObj]
    rw [tensorHom_def, Category.assoc, leftUnitor_naturality, MonoidalCategory.whiskerRight_id,
      unitors_inv_equal, unitors_equal]
    simp

/-- A tensor product of connected composites is the value of a forest. -/
theorem IsEvalTensor.exists_forest : ∀ (n : ℕ) {ps : List ℤ} {f}, ps.length ≤ n →
    F.IsEvalTensor ps f → ∃ T : Forest ps, T.value F = f
  | _, [], f, _, hf => by
    obtain ⟨l, hl⟩ := hf.exists_tori rfl
    exact ⟨.closed l, (eq_of_heq hl).symm⟩
  | 0, p :: ps, _, h, _ => absurd h (by simp)
  | n + 1, p :: ps, f, h, hf => by
    obtain ⟨as, bs, u, φ, ψ, hu, hφ, hψ, rfl⟩ := hf.exists_head
    obtain ⟨m, rfl, rfl, hu⟩ := hu.exists_mask
    obtain rfl := eq_of_heq hu
    obtain ⟨x, hx, rfl⟩ := hφ.exists_eval
    obtain ⟨T, rfl⟩ := IsEvalTensor.exists_forest n ((length_selected_le ps _).trans
      (Nat.le_of_succ_le_succ h)) hψ
    refine ⟨.node m x hx T, ?_⟩
    simp only [Forest.value, attach]
    rw [tensorHom_def, Category.assoc, leftUnitor_naturality]

/-- A composite of operations into the unit is the value of a forest. -/
theorem Generated.exists_forest {ps : List ℤ} {g} (hg : F.Generated ps [] g) :
    ∃ T : Forest ps, T.value F = g :=
  hg.isEvalTensor.exists_forest _ le_rfl

end CobordismLow.FramedFrobenius
