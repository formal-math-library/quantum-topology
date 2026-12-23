import Canon.Lemmas.Checks.Proofs.PrTensor.RigidBrTens.Collage
import Canon.PrTensor.Presentation.Proofs.Model4.Cut.FusionString

/-!
# Grids of the sub-4-category of cp-rigid braided tensor categories

A plane is cp-rigid when its boxes have enough compact projectives and those degenerate in one
direction are cp-rigid tensor categories. A Morita plane is cp-rigid as soon as its pieces along a
cover of either preorder are, and a Morita grid as soon as its planes over single colours are. So
the strings of cp-rigid Morita grids cut out a diagram with gluings, tuples and lifts.

## Main definitions

* `BraidedDualizability.BrTensModel.Plane.IsCpRigid`, `GridData.IsCpRigid`,
  `GridCondition.IsCpRigidString`, `GridCondition.cpRigidProperty`.

## Main results

* `Plane.IsCpRigid.of_cover`, `Plane.IsCpRigid.of_cover_snd`, `GridData.IsCpRigid.of_single`.
* `GridCondition.isGridLocal_cpRigidProperty`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite

namespace BraidedDualizability.BrTensModel

open Canon TensModel Cut

variable {k : Type u} [Field k] {P P₁ P₂ Q Q₁ Q₂ : Type} [Preorder P] [Preorder P₁] [Preorder P₂]
  [Preorder Q] [Preorder Q₁] [Preorder Q₂]

namespace Plane

variable {A B : Plane k P Q}

/-- A plane of the sub-4-category of cp-rigid braided tensor categories: boxes have enough compact
projectives, and those degenerate in one direction are cp-rigid tensor categories for the
composition along it. -/
structure IsCpRigid (A : Plane k P Q) : Prop where
  /-- Every box has enough compact projectives. -/
  cell : ∀ i j h p q g, PrTensor.HasEnoughCompactProjectives k (A.Cell i j h p q g)
  /-- Boxes degenerate along `P` are cp-rigid. -/
  rowPoint : ∀ i p q g, CpRigidAt (A.row p q g) i
  /-- Boxes degenerate along `Q` are cp-rigid. -/
  colPoint : ∀ i j h p, CpRigidAt (A.col i j h) p

/-- The transpose of a cp-rigid plane is cp-rigid. -/
theorem IsCpRigid.transpose (hA : A.IsCpRigid) : A.transpose.IsCpRigid where
  cell i j h p q g := hA.cell p q g i j h
  rowPoint i p q g := hA.colPoint p q g i
  colPoint i j h p := hA.rowPoint p i j h

/-- Restrictions of cp-rigid planes are cp-rigid. -/
theorem IsCpRigid.restrict (hA : A.IsCpRigid) (f : P₁ →o P) (e : Q₁ →o Q) :
    (A.restrict f e).IsCpRigid where
  cell i j h p q g := hA.cell (f i) (f j) (f.monotone h) (e p) (e q) (e.monotone g)
  rowPoint i p q g := hA.rowPoint (f i) (e p) (e q) (e.monotone g)
  colPoint i j h p := hA.colPoint (f i) (f j) (f.monotone h) (e p)

/-- A plane is cp-rigid when it is the target of an equivalence of a cp-rigid plane. -/
theorem IsCpRigid.of_hom (hA : A.IsCpRigid) (F : PlaneHom A B)
    (hF : ∀ i j h p q g, ((F.row p q g).app i j h).IsEquivalence) : B.IsCpRigid where
  cell i j h p q g := by
    have := hF i j h p q g
    have := ((F.row p q g).cocontinuous i j h).additive
    have := ((F.row p q g).cocontinuous i j h).linear
    exact PrTensorLemmas.hasEnoughCompactProjectives_of_isEquivalence k ((F.row p q g).app i j h)
      (hA.cell i j h p q g)
  rowPoint i p q g := cpRigidAt_of_hom (F.row p q g) (hA.rowPoint i p q g)
  colPoint i j h p := cpRigidAt_of_hom (F.col i j h) (hA.colPoint i j h p)

/-- A Morita plane is cp-rigid when its restrictions along a cover of the first preorder are. -/
theorem IsCpRigid.of_cover (hA : A.IsMorita) {f₁ : P₁ →o P} {f₂ : P₂ →o P} (hf : IsCover f₁ f₂)
    (h₁ : (A.restrict f₁ OrderHom.id).IsCpRigid) (h₂ : (A.restrict f₂ OrderHom.id).IsCpRigid) :
    A.IsCpRigid := by
  have split : ∀ i j : P, i ≤ j → ∀ (R : ∀ i j : P, i ≤ j → Prop),
      (∀ a b (h : a ≤ b), R _ _ (f₁.monotone h)) → (∀ a b (h : a ≤ b), R _ _ (f₂.monotone h)) →
      (∀ i m j (h : i ≤ m) (h' : m ≤ j), (∀ p q g, CpRigidAt (A.row p q g) m) →
        R i m h → R m j h' → R i j (h.trans h')) → ∀ h, R i j h := by
    intro i j h R r₁ r₂ r h'
    rcases hf i j h with ⟨a, b, hab, rfl, rfl⟩ | ⟨a, b, hab, rfl, rfl⟩ |
      ⟨a, b, c, d, hab, hcd, rfl, e, rfl⟩
    · exact r₁ a b hab
    · exact r₂ a b hab
    · have hbd : f₁ b ≤ f₂ d := e.symm ▸ f₂.monotone hcd
      refine r _ _ _ (f₁.monotone hab) hbd (fun p q g ↦ h₁.rowPoint b p q g) (r₁ a b hab) ?_
      have : ∀ (x : P) (hx : f₂ c = x) (hx' : x ≤ f₂ d), R x (f₂ d) hx' := by
        rintro x rfl hx'
        exact r₂ c d hcd
      exact this _ e.symm hbd
  have hcell : ∀ i j h p q g, PrTensor.HasEnoughCompactProjectives k (A.Cell i j h p q g) :=
    fun i j h p q g ↦
      split i j h (fun i j h ↦ PrTensor.HasEnoughCompactProjectives k (A.Cell i j h p q g))
        (fun a b h ↦ h₁.cell a b h p q g) (fun a b h ↦ h₂.cell a b h p q g)
        (fun _ _ _ h h' hm x y ↦
          hasEnoughCompactProjectives_comp h h' (hA.row p q g) (hm p q g) x y) h
  refine ⟨hcell, fun i p q g ↦ ?_, fun i j h p ↦ ?_⟩
  · rcases hf i i le_rfl with ⟨a, _, _, rfl, _⟩ | ⟨a, _, _, rfl, _⟩ |
      ⟨a, _, _, _, _, _, rfl, _, _⟩
    exacts [h₁.rowPoint a p q g, h₂.rowPoint a p q g, h₁.rowPoint a p q g]
  · exact split i j h (fun i j h ↦ CpRigidAt (A.col i j h) p)
      (fun a b h ↦ h₁.colPoint a b h p) (fun a b h ↦ h₂.colPoint a b h p)
      (fun i m j h h' hm x y ↦ cpRigidAt_of_pairs (A.colProd h h') p x y
        (hasPairGenerators_comp h h' (hA.row p p le_rfl) (hm p p le_rfl)
          (hcell i m h p p le_rfl) (hcell m j h' p p le_rfl))) h

/-- A Morita plane is cp-rigid when its restrictions along a cover of the second preorder are. -/
theorem IsCpRigid.of_cover_snd (hA : A.IsMorita) {f₁ : Q₁ →o Q} {f₂ : Q₂ →o Q}
    (hf : IsCover f₁ f₂) (h₁ : (A.restrict OrderHom.id f₁).IsCpRigid)
    (h₂ : (A.restrict OrderHom.id f₂).IsCpRigid) : A.IsCpRigid := by
  have h := IsCpRigid.of_cover (A := A.transpose) hA.transpose hf
    ((congrArg IsCpRigid (A.transpose_restrict OrderHom.id f₁)).mp h₁.transpose)
    ((congrArg IsCpRigid (A.transpose_restrict OrderHom.id f₂)).mp h₂.transpose)
  exact (congrArg IsCpRigid A.transpose_transpose).mp h.transpose

end Plane

namespace GridData

variable {m : ℕ} {L : GridData k m P Q}

/-- A grid of the sub-4-category of cp-rigid braided tensor categories: all its planes are
cp-rigid. -/
def IsCpRigid (L : GridData k m P Q) : Prop :=
  ∀ S, (L.plane S).IsCpRigid

/-- Restrictions of cp-rigid grids are cp-rigid. -/
theorem IsCpRigid.pullback {m' : ℕ} (hL : L.IsCpRigid) (φ : ColourMap m' m) (f : P₁ →o P)
    (e : Q₁ →o Q) : (L.pullback φ f e).IsCpRigid :=
  fun S ↦ (hL (φ.toFun S)).restrict f e

/-- Over no colour every plane of a Morita grid is cp-rigid. -/
theorem isCpRigid_plane_of_isColourEmpty (hL : L.IsMorita) {S : Fin m → Bool}
    (hS : IsColourEmpty S) : (L.plane S).IsCpRigid where
  cell i j h p q g := hasEnoughCompactProjectives_of_isFreeOn (hL.isFreeOn hS p q g i j h)
  rowPoint i p q g :=
    cpRigidAt_of_point i ((L.one hS).row p q g) (hL.isFreeOn hS p q g i i le_rfl)
  colPoint i j h p :=
    cpRigidAt_of_point p ((L.one hS).col i j h) (hL.isFreeOn hS p p le_rfl i j h)

/-- The product of two cp-rigid planes in a Morita grid is cp-rigid. -/
theorem isCpRigid_plane_of_sum (hL : L.IsMorita) {T U W : Fin m → Bool} (s : IsColourSum T U W)
    (hT : (L.plane T).IsCpRigid) (hU : (L.plane U).IsCpRigid) : (L.plane W).IsCpRigid where
  cell i j h p q g := PrTensorLemmas.hasEnoughCompactProjectives_deligneKelly k
    (isDeligneKellyProduct_iff.2 (hL.isDeligneProduct s p q g i j h)) (hT.cell i j h p q g)
    (hU.cell i j h p q g)
  rowPoint i p q g := cpRigidAt_of_isDeligneKellyProduct ((L.prod s).row p q g) i
    (hL.isDeligneProduct s p q g i i le_rfl) (hT.rowPoint i p q g) (hU.rowPoint i p q g)
  colPoint i j h p := cpRigidAt_of_isDeligneKellyProduct ((L.prod s).col i j h) p
    (hL.isDeligneProduct s p p le_rfl i j h) (hT.colPoint i j h p) (hU.colPoint i j h p)

/-- A Morita grid is cp-rigid when its planes over single colours are. -/
theorem IsCpRigid.of_single (hL : L.IsMorita) {single : Fin m → Fin m → Bool}
    (hs : IsSingleColour single) (h : ∀ a, (L.plane (single a)).IsCpRigid) : L.IsCpRigid := by
  suffices ∀ (n : ℕ) (S : Fin m → Bool), (Finset.univ.filter fun x ↦ S x = true).card ≤ n →
      (L.plane S).IsCpRigid from fun S ↦ this _ S le_rfl
  intro n
  induction n with
  | zero =>
    intro S hS
    refine isCpRigid_plane_of_isColourEmpty hL fun x ↦ ?_
    by_contra hx
    have : x ∈ Finset.univ.filter fun x ↦ S x = true := by simpa using hx
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hS)] at this
    exact Finset.notMem_empty x this
  | succ n ih =>
    intro S hS
    by_cases hne : ∃ a, S a = true
    · obtain ⟨a, ha⟩ := hne
      obtain ⟨S', hsum, hS'⟩ := hs.exists_rest ha
      refine isCpRigid_plane_of_sum hL hsum (h a) (ih S' ?_)
      have hsub : (Finset.univ.filter fun x ↦ S' x = true) ⊆
          (Finset.univ.filter fun x ↦ S x = true).erase a := fun x hx ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hx ⊢
        exact ⟨fun e ↦ by subst e; simp [hS'] at hx, hsum.apply_right hx⟩
      have := (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem (by simpa using ha))
      omega
    · exact isCpRigid_plane_of_isColourEmpty hL fun x ↦ by simpa using fun e ↦ hne ⟨x, e⟩

end GridData

/-- The target of a morphism from a cp-rigid grid that is an equivalence on every box is
cp-rigid. -/
theorem GridHom.IsBoxwiseEquivalence.isCpRigid {m : ℕ} {L L' : GridData k m P Q}
    {F : GridHom L L'} (hF : F.IsBoxwiseEquivalence) (hL : L.IsCpRigid) : L'.IsCpRigid :=
  fun S ↦ (hL S).of_hom (F.hom S) (hF S)

namespace GridCondition

variable {C : GridCondition k} {m m' : ℕ} {P' Q' R R' : Type} [Preorder P'] [Preorder Q']
  [Preorder R] [Preorder R']

/-- A string of grids of the sub-4-category of cp-rigid braided tensor categories: its grids are
cp-rigid. -/
def IsCpRigidString (z : C.StringCat m P Q R) : Prop :=
  ∀ β, (z.1 β).1.IsCpRigid

/-- Restrictions of cp-rigid strings are cp-rigid. -/
theorem IsCpRigidString.restrict {z : C.StringCat m P Q R} (hz : IsCpRigidString z)
    (φ : ColourMap m' m) (f : P' →o P) (e : Q' →o Q) (r : R' →o R) :
    IsCpRigidString ((restrictStrings (C := C) φ f e r).obj z) :=
  fun β ↦ (hz (r β)).pullback φ f e

variable (C) in
/-- The property of being a string of cp-rigid grids. -/
def cpRigidProperty : DiagramProperty C.stringDiagram where
  holds _ z := IsCpRigidString z
  map _ _ hz := hz.restrict _ _ _ _

/-- Cp-rigid strings are closed under isomorphisms. -/
theorem IsCpRigidString.of_iso {z z' : C.StringCat m P Q R} (e : z ≅ z')
    (hz : IsCpRigidString z) : IsCpRigidString z' :=
  fun β ↦ fst_eq_of_iso e β ▸ hz β

section Column

variable {γ : SegalGamma} {a q : SimplexCategoryᵒᵖ}

/-- An edge that is invertible up to isomorphism is cp-rigid when its source is. -/
theorem isCpRigidString_of_invertible
    {f : C.StringCat γ.card (Fin (a.unop.len + 1)) (Fin (q.unop.len + 1)) (Fin 2)}
    (hf : Universe.IsInvertibleString (GridDiagram.column C.stringDiagram γ a q) f)
    (h : IsCpRigidString (C := C) ((Universe.restrictFunctor
      (GridDiagram.column C.stringDiagram γ a q) (SimplexCategory.δ (1 : Fin 2))).obj f)) :
    IsCpRigidString f := by
  have h₀ : (f.1 0).1.IsCpRigid := (restrict_column (SimplexCategory.δ (1 : Fin 2)) f ▸ h) 0
  intro β
  obtain rfl | rfl : β = 0 ∨ β = 1 := by omega
  exacts [h₀, (isBoxwiseEquivalence_of_invertible hf (Fin.zero_le 1)).isCpRigid h₀]

variable {s : C.StringCat γ.card (Fin (a.unop.len + 1)) (Fin (q.unop.len + 1)) (Fin 3)}
  {z : C.StringCat γ.card (Fin (a.unop.len + 1)) (Fin (q.unop.len + 1)) (Fin 1)}
  (e : Nonempty ((Universe.restrictFunctor (GridDiagram.column C.stringDiagram γ a q)
      (SimplexCategory.δ (1 : Fin 3))).obj s ≅
    (Universe.restrictFunctor (GridDiagram.column C.stringDiagram γ a q)
      (SimplexCategory.σ (0 : Fin 1))).obj z))

include e

/-- A triangle with degenerate long edge begins and ends at the point it degenerates to. -/
theorem fst_eq_of_triangle (i : Fin 2) :
    s.1 ((SimplexCategory.δ (1 : Fin 3)).toOrderHom i) = z.1 0 := by
  obtain ⟨e⟩ := e
  exact (fst_eq_of_iso (eqToIso (restrict_column (SimplexCategory.δ (1 : Fin 3)) s).symm ≪≫ e ≪≫
    eqToIso (restrict_column (SimplexCategory.σ (0 : Fin 1)) z)) i).trans
      (congrArg z.1 (Subsingleton.elim (α := Fin 1) _ _))

/-- A triangle with degenerate long edge and one short edge cp-rigid is a cp-rigid string, and so
is the point it degenerates to. -/
theorem isCpRigidString_triangle (h₁ : (s.1 1).1.IsCpRigid) (hz : (z.1 0).1.IsCpRigid) :
    IsCpRigidString s ∧ IsCpRigidString z := by
  refine ⟨fun β ↦ ?_, fun β ↦ Subsingleton.elim (0 : Fin 1) β ▸ hz⟩
  obtain rfl | rfl | rfl : β = 0 ∨ β = 1 ∨ β = 2 := by omega
  exacts [(fst_eq_of_triangle e 0 : s.1 0 = z.1 0) ▸ hz, h₁,
    (fst_eq_of_triangle e 1 : s.1 2 = z.1 0) ▸ hz]

/-- A triangle whose first edge is cp-rigid, with degenerate long edge, is cp-rigid. -/
theorem isCpRigidString_triangle_fst
    (h : IsCpRigidString (C := C) ((Universe.restrictFunctor
      (GridDiagram.column C.stringDiagram γ a q) (SimplexCategory.δ (2 : Fin 3))).obj s)) :
    IsCpRigidString s ∧ IsCpRigidString z :=
  have h' := restrict_column (SimplexCategory.δ (2 : Fin 3)) s ▸ h
  isCpRigidString_triangle e (h' 1) ((fst_eq_of_triangle e 0 : s.1 0 = z.1 0) ▸ h' 0)

/-- A triangle whose second edge is cp-rigid, with degenerate long edge, is cp-rigid. -/
theorem isCpRigidString_triangle_snd
    (h : IsCpRigidString (C := C) ((Universe.restrictFunctor
      (GridDiagram.column C.stringDiagram γ a q) (SimplexCategory.δ (0 : Fin 3))).obj s)) :
    IsCpRigidString s ∧ IsCpRigidString z :=
  have h' := restrict_column (SimplexCategory.δ (0 : Fin 3)) s ▸ h
  isCpRigidString_triangle e (h' 0) ((fst_eq_of_triangle e 1 : s.1 2 = z.1 0) ▸ h' 1)

omit e in
/-- A string is cp-rigid when its front and its last edge are. -/
theorem isCpRigidString_of_string {n : ℕ}
    {z : C.StringCat γ.card (Fin (a.unop.len + 1)) (Fin (q.unop.len + 1)) (Fin (n + 1 + 1))}
    (h : IsCpRigidString (C := C) ((Universe.restrictFunctor
      (GridDiagram.column C.stringDiagram γ a q) (SimplicialSpace.frontIncl n 1)).obj z))
    (h' : IsCpRigidString (C := C) ((Universe.restrictFunctor
      (GridDiagram.column C.stringDiagram γ a q) (SimplicialSpace.backIncl n 1)).obj z)) :
    IsCpRigidString z := by
  have hf := restrict_column (SimplicialSpace.frontIncl n 1) z ▸ h
  have hb := restrict_column (SimplicialSpace.backIncl n 1) z ▸ h'
  intro β
  by_cases hβ : β.val ≤ n
  · exact hf (⟨β.val, Nat.lt_succ_of_le hβ⟩ : Fin (n + 1))
  · have : β = (SimplicialSpace.backIncl n 1).toOrderHom 1 := Fin.ext (by
      have := β.isLt
      change β.val = n + 1
      omega)
    exact this ▸ hb 1

end Column

section Local

variable (hC : ∀ {m : ℕ} {P Q : Type} [Preorder P] [Preorder Q]
  {L : GridData k m P Q}, C.holds L → L.IsMorita)

include hC

/-- A string of Morita grids is cp-rigid when its restrictions along a cover of the first preorder
are. -/
theorem isCpRigidString_of_cover {z : C.StringCat m P Q R} {φ : ColourMap m m}
    (hφ : ∀ S, φ.toFun S = S) {f₁ : P₁ →o P} {f₂ : P₂ →o P} (hf : IsCover f₁ f₂)
    (h₁ : IsCpRigidString ((restrictStrings (C := C) φ f₁ OrderHom.id OrderHom.id).obj z))
    (h₂ : IsCpRigidString ((restrictStrings (C := C) φ f₂ OrderHom.id OrderHom.id).obj z)) :
    IsCpRigidString z := fun β S ↦ by
  have a : ((z.1 β).1.plane (φ.toFun S)).IsCpRigid :=
    .of_cover ((hC (z.1 β).2).plane _) hf (h₁ β S) (h₂ β S)
  rwa [hφ S] at a

/-- A string of Morita grids is cp-rigid when its restrictions along a cover of the second preorder
are. -/
theorem isCpRigidString_of_cover_snd {z : C.StringCat m P Q R} {φ : ColourMap m m}
    (hφ : ∀ S, φ.toFun S = S) {f₁ : Q₁ →o Q} {f₂ : Q₂ →o Q} (hf : IsCover f₁ f₂)
    (h₁ : IsCpRigidString ((restrictStrings (C := C) φ OrderHom.id f₁ OrderHom.id).obj z))
    (h₂ : IsCpRigidString ((restrictStrings (C := C) φ OrderHom.id f₂ OrderHom.id).obj z)) :
    IsCpRigidString z := fun β S ↦ by
  have a : ((z.1 β).1.plane (φ.toFun S)).IsCpRigid :=
    .of_cover_snd ((hC (z.1 β).2).plane _) hf (h₁ β S) (h₂ β S)
  rwa [hφ S] at a

/-- A string over several points is cp-rigid when it is at each point. -/
theorem isCpRigidString_of_points {z : C.StringCat m P Q R}
    (h : ∀ i : Fin m, IsCpRigidString ((restrictStrings (C := C) (colourMap (SegalGamma.proj m i))
      OrderHom.id OrderHom.id OrderHom.id).obj z)) : IsCpRigidString z := fun β ↦ by
  let single : Fin m → Fin m → Bool := fun i ↦
    (colourMap (SegalGamma.proj m i)).toFun fun _ ↦ true
  have hs : IsSingleColour single := fun a x ↦ by
    by_cases e : x = a <;> simp [single, colourMap, SegalGamma.proj, e]
  exact .of_single (hC (z.1 β).2) hs fun i ↦
    (congrArg Plane.IsCpRigid (Plane.restrict_id _)).mp (h i β fun _ ↦ true)

/-- With the second direction fixed the property is local. -/
theorem isLocal_cpRigidProperty_atSecond (q : SimplexCategory) :
    DiagramProperty.IsLocal (P := GridDiagram.atSecond C.stringDiagram q)
      ((cpRigidProperty C).precomp (GridDiagram.secondIndex q)) where
  of_iso e h := IsCpRigidString.of_iso e h
  of_invertible γ a _ hf h := isCpRigidString_of_invertible (γ := γ) (a := a) (q := op q) hf h
  triangle_fst γ a _ _ e _ h :=
    isCpRigidString_triangle_fst (γ := γ) (a := a) (q := op q) e h
  triangle_snd γ a _ _ e _ h :=
    isCpRigidString_triangle_snd (γ := γ) (a := a) (q := op q) e h
  of_string γ a {_} _ h h' := isCpRigidString_of_string (γ := γ) (a := a) (q := op q) h h'
  of_glue {a _} _ _ h h' :=
    isCpRigidString_of_cover hC (fun _ ↦ rfl)
      (isCover_front_back (SimplicialSpace.frontIncl a 1).toOrderHom
        (SimplicialSpace.backIncl a 1).toOrderHom (fun _ ↦ rfl) rfl rfl) h h'
  of_tuple _ _ h := isCpRigidString_of_points hC h

/-- With the first direction fixed the property is local. -/
theorem isLocal_cpRigidProperty_atFirst (a : SimplexCategory) :
    DiagramProperty.IsLocal (P := GridDiagram.atFirst C.stringDiagram a)
      ((cpRigidProperty C).precomp (GridDiagram.firstIndex a)) where
  of_iso e h := IsCpRigidString.of_iso e h
  of_invertible γ q _ hf h := isCpRigidString_of_invertible (γ := γ) (a := op a) (q := q) hf h
  triangle_fst γ q _ _ e _ h :=
    isCpRigidString_triangle_fst (γ := γ) (a := op a) (q := q) e h
  triangle_snd γ q _ _ e _ h :=
    isCpRigidString_triangle_snd (γ := γ) (a := op a) (q := q) e h
  of_string γ q {_} _ h h' := isCpRigidString_of_string (γ := γ) (a := op a) (q := q) h h'
  of_glue {p _} _ _ h h' :=
    isCpRigidString_of_cover_snd hC (fun _ ↦ rfl)
      (isCover_front_back (SimplicialSpace.frontIncl p 1).toOrderHom
        (SimplicialSpace.backIncl p 1).toOrderHom (fun _ ↦ rfl) rfl rfl) h h'
  of_tuple _ _ h := isCpRigidString_of_points hC h

/-- The cp-rigid strings of Morita grids are local in both directions. -/
theorem isGridLocal_cpRigidProperty : (cpRigidProperty C).IsGridLocal :=
  ⟨isLocal_cpRigidProperty_atSecond hC, isLocal_cpRigidProperty_atFirst hC⟩

end Local

end GridCondition

end BraidedDualizability.BrTensModel
