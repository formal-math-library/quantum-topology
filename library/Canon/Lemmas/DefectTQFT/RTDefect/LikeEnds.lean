/-
Points from which like lines leave.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.InvariantPoints
import Canon.Lemmas.FurtherTheory.RTDefect.ParallelLines
import Canon.Lemmas.FurtherNotions.RTDefect.LabelStrands

/-!
# The exchange of like lines at a point

Inside a region the sphere around a point only has the ends of lines.  Then every braid that
permutes like ends is a symmetry.

## Main results

* `DefectTQFT.RTDefect.row_comp_rep`: such braids do not change an invariant state.
* `DefectTQFT.RTDefect.hom_eq_zero_of_odd`: if an exchange of two lines changes the sign, then only
  zero is invariant where the two leave a point.
* `DefectTQFT.RTDefect.exists_state_of_odd`: there are other states.
-/

open CategoryTheory MonoidalCategory TensorCat BraidRep Braid Finset
open DefectTQFT DefectTQFT.RTDefect DefectTQFT.StratifiedComplex FurtherTheory.RTDefect

noncomputable section

universe v

namespace DefectTQFT.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}

/-- Braided functors carry objects whose exchange gives a sign to such objects. -/
theorem braiding_map_eq_neg {A B : Type*} [Category* A] [MonoidalCategory A] [BraidedCategory A]
    [Preadditive A] [Category* B] [MonoidalCategory B] [BraidedCategory B] [Preadditive B]
    (F : A ⥤ B) [F.Braided] [F.Additive] {X : A} (h : (β_ X X).hom = -𝟙 _) :
    (β_ (F.obj X) (F.obj X)).hom = -𝟙 _ := by
  rw [← cancel_mono (Functor.LaxMonoidal.μ F X X), ← Functor.LaxBraided.braided, h]
  simp

/-- Around a point inside a region braids of like ends of lines do not change an invariant state. -/
theorem row_comp_rep {d : SphereDrawing P E} {left right : ℕ}
    {back : ∀ b, Fin (d.marks b).length → ℕ} {he : IsEquator d left right back}
    {y : PointLabel he} {like} (hy : y.IsInvariant like)
    (hd : ∀ s w, d.sphere.label s ≠ some ⟨2, w⟩) {β : BraidGroup (size d.marks)}
    {π : Equiv.Perm (Puncture d.marks)}
    (h : ∀ q, (π q).1 = q.1 ∧ d.strand (π q).1 (π q).2 = d.strand q.1 q.2 ∧
      place (π q) = BraidGroup.toPerm _ β (place q)) {Z : (regionProduct E d.regions).carrier}
    (c : ∀ X : StrandLabel P E d.regions, 𝟙_ _ ⟶ Z ⊗ X.obj)
    (z : ∀ X : StrandLabel P E d.regions, X.obj ⟶ Z) :
    y.row (fun i => c (d.strand false i)) (fun i => z (d.strand true i)) ≫
        (rep Z (size d.marks) β).hom =
      y.row (fun i => c (d.strand false i)) fun i => z (d.strand true i) := by
  have H := hy β π 0 ⟨h, fun q q' m m' ⟨l, u, u', _, _, hl, h', _⟩ => ?_⟩
    (fun _ _ => CategoryTheory.Iso.refl _) (fun b i => isTurn_zero _) Z c z
  · refine Eq.trans (congrArg (· ≫ _) (congrArg₂ y.row (funext fun i => ?_) (funext fun i => ?_))) H
    · exact ((congrArg (_ ≫ ·) (MonoidalCategory.whiskerLeft_id _ _)).trans
        (Category.comp_id _)).symm
    · exact (Category.id_comp _).symm
  · obtain ⟨t, rfl⟩ := h'
    first
    | obtain ⟨-, w, hw⟩ := (List.isChain_cons_cons.1 hl.1).1
      exact (hd _ _ hw).elim
    | obtain ⟨-, w, hw⟩ := (List.isChain_cons_cons.1 hl.2.1).1
      exact (hd _ _ hw).elim

/-- If exchanging two like ends gives a sign, no state but zero is a label of the point from which
two such lines leave. -/
theorem hom_eq_zero_of_braiding {d : SphereDrawing P E} {left right : ℕ}
    {back : ∀ b, Fin (d.marks b).length → ℕ} {he : IsEquator d left right back}
    {y : PointLabel he} {like} (hy : y.IsInvariant like)
    (hd : ∀ s w, d.sphere.label s ≠ some ⟨2, w⟩) (h₀ : (d.marks false).length = 0)
    (h₁ : (d.marks true).length = 2) {X : StrandLabel P E d.regions} (hX : ∀ i, d.strand true i = X)
    (h2 : (2 : k) ≠ 0) (hβ : (β_ X.obj X.obj).hom = -𝟙 _) : y.hom = 0 := by
  classical
  have key := fun β π h => row_comp_rep (d := d) hy hd (β := β) (π := π) h (Z := X.obj)
    (fun _ => 0) (Function.update (fun _ => 0) X (𝟙 _))
  obtain ⟨sphere, h₁', regions, h₂', marks, h₃', h₄', h₅', strand, tangent, around, h₆'⟩ := d
  change StrandLabel P E regions at X
  obtain ⟨a, b, hab⟩ := List.length_eq_two.1 h₁
  obtain rfl : marks = fun t => if t then [a, b] else [] :=
    funext (Bool.rec (List.length_eq_zero_iff.1 h₀) hab)
  obtain rfl : strand = fun _ _ => X := by
    funext t i
    cases t
    exacts [i.elim0, hX i]
  have key := key (BraidGroup.σ (n := 2) (0 : Fin 1))
    (Equiv.swap ⟨true, (0 : Fin 2)⟩ ⟨true, (1 : Fin 2)⟩) ?_
  · let z' : ∀ Y : StrandLabel P E regions, Y.obj ⟶ X.obj := Function.update (fun _ => 0) X (𝟙 _)
    have hz : z' X = 𝟙 X.obj := Function.update_self ..
    have hr := bendLower_zero_two (X := fun _ : Fin 0 => X.obj) (fun _ => 0) y.hom fun _ => hz
    have e : braidRow X.obj 2 (BraidGroup.σ (n := 2) (0 : Fin 1)) = -𝟙 _ := braidRow_σ_eq_neg hβ
    have h := (congrArg₂ (· ≫ ·) hr e).symm.trans (key.trans hr)
    have h : -y.hom = y.hom :=
      ((Preadditive.comp_neg _ _).trans (congrArg Neg.neg (Category.comp_id _))).symm.trans h
    have h : (2 : k) • y.hom = 0 := by
      rw [two_smul]
      nth_rw 1 [← h]
      exact neg_add_cancel _
    exact (smul_eq_zero.1 h).resolve_left h2
  · rintro ⟨t, i⟩
    cases t
    · exact i.elim0
    · change Fin 2 at i
      have hσ : BraidGroup.toPerm 2 (BraidGroup.σ (n := 2) (0 : Fin 1)) = Equiv.swap 0 1 :=
        BraidGroup.toPerm_σ_eq_swap (n := 2) (0 : Fin 1)
      fin_cases i
      · exact ⟨rfl, rfl, (DFunLike.congr_fun hσ 0).symm⟩
      · exact ⟨rfl, rfl, (DFunLike.congr_fun hσ 1).symm⟩

attribute [local instance] regionPivotal

/-- If exchanging two copies of the object `X` gives a sign, no state but zero is a label of a point
from which two lines with this object leave. -/
theorem hom_eq_zero_of_odd {r : ι} {X : C r}
    (h : IsRibbon (regionProduct E (insideRegions r 0)).twist) (hX : (θ r).hom.app X = 𝟙 X)
    (hβ : (β_ X X).hom = -𝟙 _) (h2 : (2 : k) ≠ 0) {d : SphereDrawing P E} {left right : ℕ}
    {back : ∀ b, Fin (d.marks b).length → ℕ} {he : IsEquator d left right back}
    {y : PointLabel he} {like} (hy : y.IsInvariant like)
    (hd : ∀ s w, d.sphere.label s ≠ some ⟨2, w⟩) (h₀ : (d.marks false).length = 0)
    (h₁ : (d.marks true).length = 2)
    (hl : ∀ i : Fin (d.marks true).length,
      d.sphere.label {(d.marks true)[i]} = some ⟨1, bulkLine P E r X h hX⟩) : y.hom = 0 := by
  obtain ⟨hx, -⟩ := exists_strand_line d true ⟨0, by omega⟩ (hl _)
  refine hom_eq_zero_of_braiding hy hd h₀ h₁ (X := .inl ⟨_, hx⟩)
    (fun i => (exists_strand_line d true i (hl i)).choose_spec) h2 ?_
  exact braiding_map_eq_neg (FurtherNotions.RTDefect.regionInclusion E hx)
    (braiding_map_eq_neg (regionFunctor E _ (mem_insideRegions r 0)) hβ)

/-- Such a point has other states if there is a morphism to the product of the two objects. -/
theorem exists_state_of_odd {r : ι} {X : C r}
    (h : IsRibbon (regionProduct E (insideRegions r 0)).twist) (hX : (θ r).hom.app X = 𝟙 X)
    {f : 𝟙_ (C r) ⟶ X ⊗ X} (hf : f ≠ 0) :
    ∃ (d : SphereDrawing P E) (left right : ℕ) (back : ∀ b, Fin (d.marks b).length → ℕ)
      (he : IsEquator d left right back) (y : PointLabel he),
        (∀ s w, d.sphere.label s ≠ some ⟨2, w⟩) ∧
        (d.marks false).length = 0 ∧ (d.marks true).length = 2 ∧
        (∀ i : Fin (d.marks true).length,
          d.sphere.label {(d.marks true)[i]} = some ⟨1, bulkLine P E r X h hX⟩) ∧ y.hom ≠ 0 := by
  let n (b : Bool) : ℕ := if b then 2 else 0
  obtain ⟨d, hn, hd, hw, hx⟩ := exists_parallelDrawing P E r (n := n)
    (x := fun _ _ => bulkLine P E r X h hX) fun b i => ⟨rfl, fun _ => rfl⟩
  have hr : r ∈ d.regions := hd ▸ mem_insideRegions r 0
  obtain ⟨F⟩ := nonempty_linearEquiv_rows hr (hd.trans (insideRegions_eq r 0)) hn (fun _ _ => X)
    fun b i => by
      obtain ⟨hR, h⟩ := exists_strand_line d.toSphereDrawing b i (hx b i).1
      exact ⟨((FurtherNotions.RTDefect.regionInclusionIso E hR r (mem_insideRegions r 0)).app _).symm ≪≫
        eqToIso (congrArg StrandLabel.obj h).symm⟩
  let g : orderedTensor (fun _ : Fin (n false) => X) ⟶ orderedTensor fun _ : Fin (n true) => X :=
    f ≫ X ◁ (ρ_ X).inv
  have hg : g ≠ 0 := fun h => hf ((cancel_mono (X ◁ (ρ_ X).inv)).1 (h.trans Limits.zero_comp.symm))
  have ha : d.HasArcs := fun _ _ h => (hw _ _ h.2.choose_spec).elim
  obtain ⟨y, hy⟩ : ∃ y : d.Label, y.hom = F g :=
    (FurtherNotions.RTDefect.exists_label_iff ha).2 fun behind b i _ _ _ _ _ _ _ _ _ h =>
      (hw _ _ (label_end d b i behind h).1).elim
  exact ⟨d.toSphereDrawing, _, _, _, _, y, hw, hn false, hn true,
    fun i => (hx true i).1, fun h => hg (F.map_eq_zero_iff.1 (hy.symm.trans h))⟩

end DefectTQFT.RTDefect
