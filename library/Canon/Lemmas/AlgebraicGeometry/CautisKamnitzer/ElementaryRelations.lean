/-
The relations between the classes of elementary kernels.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.KernelClasses
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.CapCupComponent
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.CapExchange
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.CrossingCrossingExchange
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.CrossingExchangeKernels
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.CurlKink
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.DiagonalUnit
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.KernelAssociativity
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.PitchforkKernels
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.Zigzag

/-!
# The relations between the classes of elementary kernels

Convolution of kernels is associative with the diagonal as unit on bounded coherent kernels, caps,
cups and crossings move past distant caps and cups, a crossing of opposite orientations absorbs the
cap below it, and the zigzag and the pitchforks are proved.  The curls, the second and third
Reidemeister moves and the exchange of two crossings follow, so the relations between the classes of
elementary kernels hold in large ambient spaces.

## Main results

* `CautisKamnitzer.nonempty_crossingKernel_reidemeisterThree`
* `CautisKamnitzer.nonempty_crossingKernel_reidemeisterTwo`
* `CautisKamnitzer.eventualKernelRelations`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry GradedRingDiagram Limits

namespace CautisKamnitzer

open Evaluation

/-- Sheaves in degree zero over equal diagrams of rings agree. -/
theorem singleFunctor_obj_heq {ι : Type} [Preorder ι] {X Y : GradedRingDiagram ι} (h : X = Y)
    {M : X.Modules} {M' : Y.Modules} (hM : HEq M M') :
    HEq ((DerivedCategory.singleFunctor X.Modules 0).obj M)
      ((DerivedCategory.singleFunctor Y.Modules 0).obj M') := by
  subst h; obtain rfl := eq_of_heq hM; rfl

section Diagonal

variable {w : Fin 2 → ℤ} {N n : ℕ} {hn₂ : n + 2 ≤ N}

/-- The kernel of the identity is the sheaf of the diagonal in degree zero.  (The steps and their
arguments are spelt out so that no functor is unfolded when the proof is checked.) -/
theorem diagonalObject_eq : diagonalObject hn₂ 2 w =
    (DerivedCategory.singleFunctor
      ((chartDiagram hn₂ 2 w).prod (chartDiagram hn₂ 2 w)).Modules 0).obj
      (diagonalSheaf hn₂ 2 w) :=
  ((congrArg (fun f => f hn₂ 2 w) (rfl : @diagonalObject N n = fun h d w =>
      inDegreeZero h d w (diagonalSheaf h d w))).trans
    (congrArg (fun f => f hn₂ 2 w (diagonalSheaf hn₂ 2 w)) (rfl : @inDegreeZero N n =
      fun h d w M =>
        (DerivedCategory.singleFunctor (crossingProduct h d w).Modules 0).obj M))).trans
    (eq_of_heq (singleFunctor_obj_heq (X := crossingProduct hn₂ 2 w)
      (Y := (chartDiagram hn₂ 2 w).prod (chartDiagram hn₂ 2 w)) (M := diagonalSheaf hn₂ 2 w)
      (M' := diagonalSheaf hn₂ 2 w) rfl HEq.rfl))

/-- A bounded coherent kernel composed with the kernel of the identity is the kernel. -/
theorem nonempty_kernelComp_diagonalObject_right {c : ℕ} {hc : c ≤ N}
    (K : DerivedCategory ((chartDiagram hn₂ 2 w).prod (chartDiagram hc 2 w)).Modules)
    (hK : isBoundedCoherent _ K) : Nonempty (kernelComp K (diagonalObject hn₂ 2 w) ≅ K) := by
  rw [diagonalObject_eq]; exact nonempty_kernelComp_diagonalSheaf_right _ 2 w K hK

/-- The kernel of the identity composed with a bounded coherent kernel is the kernel. -/
theorem nonempty_kernelComp_diagonalObject_left {a : ℕ} {ha : a ≤ N}
    (K : DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hn₂ 2 w)).Modules)
    (hK : isBoundedCoherent _ K) : Nonempty (kernelComp (diagonalObject hn₂ 2 w) K ≅ K) := by
  rw [diagonalObject_eq]; exact nonempty_kernelComp_diagonalSheaf_left _ 2 w K hK

end Diagonal

/-- **The second move of Reidemeister** for the kernels of all orientations. -/
theorem nonempty_crossingKernel_reidemeisterTwo {w : Fin 2 → ℤ} {N n : ℕ} (hn : n ≤ N)
    (hn₂ : n + 2 ≤ N) (i : Fin (n + 1))
    (x y o : Bool) :
    Nonempty (kernelComp (crossingKernel w hn₂ (crossingType x y o) i)
      (crossingKernel w hn₂ (crossingType y x (!o)) i) ≅
      (DerivedCategory.singleFunctor _ 0).obj (diagonalSheaf hn₂ 2 w)) :=
  nonempty_crossingKernel_inverse (e := 0) (hn' := hn) nonempty_kernelComp_assoc
    nonempty_kernelComp_diagonalObject_right
    (fun j => nonempty_capObject_conv_cupObject hn₂ hn 2 w j)
    (fun j => nonempty_crossingKernel_conv_capKernel_iso hn₂ hn j w 2 (Or.inl rfl))
    (fun j => nonempty_crossingKernel_conv_capKernel_iso hn₂ hn j w 3 (Or.inr rfl))
    i x y o

section Exchanges

variable {w : Fin 2 → ℤ} {N n : ℕ} (hn₂ : n + 2 ≤ N) (hn₄ : n + 2 + 2 ≤ N) (l : Fin 4)
  {i j : Fin (n + 1)} (hij : i.val ≤ j.val)
include hij

/-- A crossing to the left of a cap moves past it. -/
theorem nonempty_crossingKernel_capKernel_right :
    Nonempty (kernelComp (crossingKernel w hn₄ l ⟨i.val, by omega⟩)
        (capKernel w hn₂ hn₄ ⟨j.val + 2, by omega⟩) ≅
      kernelComp (capKernel w hn₂ hn₄ ⟨j.val + 2, by omega⟩) (crossingKernel w hn₂ l i)) :=
  nonempty_crossingKernel_exchange_capKernel
    (fun hn hn₂ l i hl => nonempty_crossingKernel_conv_capKernel_iso hn₂ hn i w l hl) hn₂ hn₄
    (Or.inl ⟨rfl, by simpa using hij⟩) l

/-- A crossing to the right of a cap moves past it. -/
theorem nonempty_capKernel_crossingKernel_right :
    Nonempty (kernelComp (capKernel w hn₂ hn₄ ⟨i.val, by omega⟩) (crossingKernel w hn₂ l j) ≅
      kernelComp (crossingKernel w hn₄ l ⟨j.val + 2, by omega⟩)
        (capKernel w hn₂ hn₄ ⟨i.val, by omega⟩)) :=
  (nonempty_crossingKernel_exchange_capKernel
    (fun hn hn₂ l i hl => nonempty_crossingKernel_conv_capKernel_iso hn₂ hn i w l hl) hn₂ hn₄
    (Or.inr ⟨rfl, hij⟩) l).map Iso.symm

/-- A crossing to the left of a cup moves past it. -/
theorem nonempty_crossingKernel_cupKernel_right :
    Nonempty (kernelComp (crossingKernel w hn₂ l i)
        (cupKernel w hn₄ hn₂ ⟨j.val + 2, by omega⟩) ≅
      kernelComp (cupKernel w hn₄ hn₂ ⟨j.val + 2, by omega⟩)
        (crossingKernel w hn₄ l ⟨i.val, by omega⟩)) :=
  (nonempty_cupKernel_exchange_crossingKernel
    (fun hn hn₂ l i hl => nonempty_crossingKernel_conv_capKernel_iso hn₂ hn i w l hl) hn₂ hn₄
    (Or.inl ⟨rfl, by simpa using hij⟩) l).map Iso.symm

/-- A crossing to the right of a cup moves past it. -/
theorem nonempty_cupKernel_crossingKernel_right :
    Nonempty (kernelComp (cupKernel w hn₄ hn₂ ⟨i.val, by omega⟩)
        (crossingKernel w hn₄ l ⟨j.val + 2, by omega⟩) ≅
      kernelComp (crossingKernel w hn₂ l j) (cupKernel w hn₄ hn₂ ⟨i.val, by omega⟩)) :=
  nonempty_cupKernel_exchange_crossingKernel
    (fun hn hn₂ l i hl => nonempty_crossingKernel_conv_capKernel_iso hn₂ hn i w l hl) hn₂ hn₄
    (Or.inr ⟨rfl, hij⟩) l

include hn₂ in
/-- Two distant crossings commute. -/
theorem nonempty_crossingKernel_crossingKernel_right (l' : Fin 4) :
    Nonempty (kernelComp (crossingKernel w hn₄ l ⟨i.val, by omega⟩)
        (crossingKernel w hn₄ l' ⟨j.val + 2, by omega⟩) ≅
      kernelComp (crossingKernel w hn₄ l' ⟨j.val + 2, by omega⟩)
        (crossingKernel w hn₄ l ⟨i.val, by omega⟩)) := by
  refine nonempty_crossingKernel_exchange (e := 0) (hn' := hn₂) nonempty_kernelComp_assoc
    nonempty_kernelComp_diagonalObject_left
    nonempty_kernelComp_diagonalObject_right
    (fun k => nonempty_capObject_conv_cupObject hn₄ hn₂ 2 w k)
    (fun k => nonempty_crossingKernel_conv_capKernel_iso hn₄ hn₂ k w 2 (Or.inl rfl))
    (fun k => nonempty_crossingKernel_conv_capKernel_iso hn₄ hn₂ k w 3 (Or.inr rfl))
    (A := crossingKernel w hn₂ 3 j) (B := crossingKernel w hn₂ 2 j)
    ((nonempty_capKernel_crossingKernel_right hn₂ hn₄ 3 hij).map Iso.symm)
    (nonempty_cupKernel_crossingKernel_right hn₂ hn₄ 2 hij) ?_ l l'
  exact ⟨(nonempty_kernelComp_assoc _ _ _).some.symm ≪≫
    ((kernelConvolution hn₄ hn₂ hn₂ 2 w).mapIso
      (nonempty_crossingKernel_reidemeisterTwo (by omega) hn₂ j true false false).some).app _ ≪≫
    (nonempty_kernelComp_diagonalSheaf_left _ 2 w _ (isBoundedCoherent_cupKernel w hn₄ hn₂ _)).some⟩

end Exchanges

section Pitchfork

variable {w : Fin 2 → ℤ} {N n : ℕ}

/-- Both curls of a crossing of like orientations, by a pitchfork, a kink and a zigzag. -/
theorem nonempty_crossingKernel_curl (hn : n ≤ N) (hn₂ : n + 2 ≤ N) (i : ℕ) (hi : i < n) (l : Fin 4)
    (hl : l = 0 ∨ l = 1) :
    Nonempty (kernelComp (cupKernel w hn₂ hn ⟨i + 1, by omega⟩)
        (kernelComp (crossingKernel w hn₂ l ⟨i, by omega⟩)
          (capKernel w hn hn₂ ⟨i + 1, by omega⟩)) ≅
      (DerivedCategory.singleFunctor _ 0).obj (diagonalSheaf hn 2 w)) ∧
    Nonempty (kernelComp (cupKernel w hn₂ hn ⟨i, by omega⟩)
        (kernelComp (crossingKernel w hn₂ l ⟨i + 1, by omega⟩)
          (capKernel w hn hn₂ ⟨i, by omega⟩)) ≅
      (DerivedCategory.singleFunctor _ 0).obj (diagonalSheaf hn 2 w)) := by
  have key {p q : Fin (n + 1)} {t t' : Fin 4}
      (fork : Nonempty (kernelComp (cupKernel w hn₂ hn p) (crossingKernel w hn₂ t q) ≅
        kernelComp (cupKernel w hn₂ hn q) (crossingKernel w hn₂ t' p)))
      (kink : Nonempty (kernelComp (crossingKernel w hn₂ t' p) (capKernel w hn hn₂ p) ≅
        capKernel w hn hn₂ p))
      (zigzag : Nonempty (kernelComp (cupKernel w hn₂ hn q) (capKernel w hn hn₂ p) ≅
        (DerivedCategory.singleFunctor _ 0).obj (diagonalSheaf hn 2 w))) :
      Nonempty (kernelComp (cupKernel w hn₂ hn p)
          (kernelComp (crossingKernel w hn₂ t q) (capKernel w hn hn₂ p)) ≅
        (DerivedCategory.singleFunctor _ 0).obj (diagonalSheaf hn 2 w)) :=
    ⟨(nonempty_kernelComp_assoc _ _ _).some.symm ≪≫
      ((kernelConvolution hn hn₂ hn 2 w).mapIso fork.some).app _ ≪≫
      (nonempty_kernelComp_assoc _ _ _).some ≪≫
      ((kernelConvolution hn hn₂ hn 2 w).obj _).mapIso kink.some ≪≫
      zigzag.some⟩
  have z := nonempty_cupKernel_conv_capKernel hn hn₂ w hi
  rcases hl with rfl | rfl
  · exact ⟨key (nonempty_crossingKernel_pitchfork hi hn hn₂ false false true).2
        (nonempty_crossingKernel_conv_capKernel_iso hn₂ hn _ w _ (Or.inr rfl)) z.1,
      key ((nonempty_crossingKernel_pitchfork hi hn hn₂ true false false).2.map Iso.symm)
        (nonempty_crossingKernel_conv_capKernel_iso hn₂ hn _ w _ (Or.inr rfl)) z.2⟩
  · exact ⟨key (nonempty_crossingKernel_pitchfork hi hn hn₂ false false false).2
        (nonempty_crossingKernel_conv_capKernel_iso hn₂ hn _ w _ (Or.inl rfl)) z.1,
      key ((nonempty_crossingKernel_pitchfork hi hn hn₂ true false true).2.map Iso.symm)
        (nonempty_crossingKernel_conv_capKernel_iso hn₂ hn _ w _ (Or.inl rfl)) z.2⟩

/-- **The third move of Reidemeister** for the kernels of all orientations. -/
theorem nonempty_crossingKernel_reidemeisterThree (hn : n ≤ N) (hn₂ : n + 2 ≤ N) (i : ℕ)
    (hi : i < n) (x y z o : Bool) :
    Nonempty (kernelComp (crossingKernel w hn₂ (crossingType x y o) ⟨i, by omega⟩)
        (kernelComp (crossingKernel w hn₂ (crossingType x z o) ⟨i + 1, by omega⟩)
          (crossingKernel w hn₂ (crossingType y z o) ⟨i, by omega⟩)) ≅
      kernelComp (crossingKernel w hn₂ (crossingType y z o) ⟨i + 1, by omega⟩)
        (kernelComp (crossingKernel w hn₂ (crossingType x z o) ⟨i, by omega⟩)
          (crossingKernel w hn₂ (crossingType x y o) ⟨i + 1, by omega⟩))) :=
  nonempty_crossingKernel_braid (e := 0) (hn' := hn) (i := ⟨i, by omega⟩) (i' := ⟨i + 1, by omega⟩)
    nonempty_kernelComp_assoc
    nonempty_kernelComp_diagonalObject_left
    nonempty_kernelComp_diagonalObject_right
    (fun j => nonempty_capObject_conv_cupObject hn₂ hn 2 w j)
    (fun j => nonempty_crossingKernel_conv_capKernel_iso hn₂ hn j w 2 (Or.inl rfl))
    (fun j => nonempty_crossingKernel_conv_capKernel_iso hn₂ hn j w 3 (Or.inr rfl))
    (nonempty_crossingKernel_pitchfork hi hn hn₂ true false false).1
    (nonempty_crossingKernel_pitchfork hi hn hn₂ true false false).2
    rfl x y z o

end Pitchfork

section Classes

variable {w : Fin 2 → ℤ} {N a b b' c : ℕ}

/-- Composites along equalities are equal with the composites that they relabel. -/
theorem heq_comp_of_eq {K : ℕ → ℕ → Type 1} {conv : ∀ {a b c}, K b c → K a b → K a c}
    {a b b' c a' d d' c' a₁ b₁ b₂ c₁ : ℕ} {f₁ : K b₁ c₁} {g₁ : K a₁ b₁} {f₂ : K b₂ c₁}
    {g₂ : K a₁ b₂} (key : conv f₁ g₁ = conv f₂ g₂) {f : K b c} {g : K a b'} {f' : K d c'}
    {g' : K a' d'} {e : b' = b} {e' : d' = d} (hf : HEq f f₁) (hg : HEq g g₁) (hf' : HEq f' f₂)
    (hg' : HEq g' g₂) (ha : a = a₁) (hc : c = c₁) (hb : b = b₁) (ha' : a' = a₁) (hc' : c' = c₁)
    (hd : d = b₂) : HEq (Evaluation.comp @conv f g e) (Evaluation.comp @conv f' g' e') := by
  subst ha hc hb ha' hc' hd e e'
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  obtain rfl := eq_of_heq hf'
  obtain rfl := eq_of_heq hg'
  exact heq_of_eq key

/-- Equal composites of classes from isomorphic composites of kernels. -/
theorem composeClasses_eq_composeClasses (hb : b ≤ N) (hb' : b' ≤ N)
    {f : CoherentKernel w N b c} {g : CoherentKernel w N a b}
    {f' : CoherentKernel w N b' c} {g' : CoherentKernel w N a b'}
    (h : ∀ ha hc, Nonempty (kernelComp (f hb hc).obj (g ha hb).obj ≅
      kernelComp (f' hb' hc).obj (g' ha hb').obj)) :
    composeClasses (kernelClass f) (kernelClass g) =
      composeClasses (kernelClass f') (kernelClass g') := by
  rw [← kernelClass_composeKernels, ← kernelClass_composeKernels]
  refine kernelClass_eq fun ha hc => ?_
  simp only [composeKernels, dif_pos hb, dif_pos hb']
  exact h ha hc

/-- A composite of classes equal to a class from an isomorphism of kernels. -/
theorem composeClasses_eq_kernelClass (hb : b ≤ N)
    {f : CoherentKernel w N b c} {g : CoherentKernel w N a b} {K : CoherentKernel w N a c}
    (h : ∀ ha hc, Nonempty (kernelComp (f hb hc).obj (g ha hb).obj ≅ (K ha hc).obj)) :
    composeClasses (kernelClass f) (kernelClass g) = kernelClass K := by
  rw [← kernelClass_composeKernels]
  refine kernelClass_eq fun ha hc => ?_
  simp only [composeKernels, dif_pos hb]
  exact h ha hc

/-- Isomorphisms pass along equalities of their ends. -/
theorem nonempty_iso_congr {C : Type*} [Category C] {X X' Y Y' : C} (hX : X = X') (hY : Y = Y')
    (h : Nonempty (X' ≅ Y')) : Nonempty (X ≅ Y) := by
  subst hX hY; exact h

/-- Composites of equal kernels are equal. -/
theorem kernelComp_congr {ha : a ≤ N} {hb : b ≤ N} {hc : c ≤ N}
    {K K' : DerivedCategory ((chartDiagram hb 2 w).prod (chartDiagram hc 2 w)).Modules}
    {L L' : DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules}
    (hK : K = K') (hL : L = L') : kernelComp K L = kernelComp K' L' := by
  subst hK hL; rfl

/-- The kernel underlying a composite, when the middle variety fits. -/
theorem composeKernels_obj {f : CoherentKernel w N b c} {g : CoherentKernel w N a b}
    {ha : a ≤ N} (hb : b ≤ N) {hc : c ≤ N}
    {K : DerivedCategory ((chartDiagram hb 2 w).prod (chartDiagram hc 2 w)).Modules}
    {L : DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules}
    (hK : (f hb hc).obj = K) (hL : (g ha hb).obj = L) :
    (composeKernels f g ha hc).obj = kernelComp K L := by
  subst hK hL
  simp only [composeKernels, dif_pos hb]

/-- The kernel underlying the unit. -/
theorem unitKernel_obj (ha : a ≤ N) : (unitKernel w N a ha ha).obj =
    (DerivedCategory.singleFunctor _ 0).obj (diagonalSheaf ha 2 w) := by
  rw [unitKernel]

/-- Every class is the class of a kernel. -/
theorem exists_kernelClass_eq (x : KernelClass w N a b) : ∃ F, kernelClass F = x :=
  ⟨fun ha hb => (x ha hb).out, funext₂ fun _ _ => Quotient.out_eq _⟩

end Classes

variable {w : Fin 2 → ℤ}

/-- Distant pieces change their heights in classes. -/
theorem eventually_interchange (s s' : Shape) (i m r : ℕ) : ∀ᶠ N in Filter.atTop,
    HEq (Evaluation.comp (K := KernelClass w N) (@composeClasses w N)
        (placed (K := KernelClass w N) (fun k j => kernelClass (capCoherent w N k j))
          (fun k j => kernelClass (cupCoherent w N k j))
          (fun t k j => kernelClass (crossingCoherent w N t k j)) s i (m + s'.bot + r))
        (placed (K := KernelClass w N) (fun k j => kernelClass (capCoherent w N k j))
          (fun k j => kernelClass (cupCoherent w N k j))
          (fun t k j => kernelClass (crossingCoherent w N t k j)) s' (i + s.top + m) r)
        (by omega))
      (Evaluation.comp (K := KernelClass w N) (@composeClasses w N)
        (placed (K := KernelClass w N) (fun k j => kernelClass (capCoherent w N k j))
          (fun k j => kernelClass (cupCoherent w N k j))
          (fun t k j => kernelClass (crossingCoherent w N t k j)) s' (i + s.bot + m) r)
        (placed (K := KernelClass w N) (fun k j => kernelClass (capCoherent w N k j))
          (fun k j => kernelClass (cupCoherent w N k j))
          (fun t k j => kernelClass (crossingCoherent w N t k j)) s i (m + s'.top + r))
        (by omega)) := by
  filter_upwards [Filter.eventually_ge_atTop (i + m + r + 2 + 2)] with N hN
  have hn : i + m + r ≤ N := by omega
  have hn₂ : i + m + r + 2 ≤ N := by omega
  let p : Fin (i + m + r + 1) := ⟨i, by omega⟩
  let q : Fin (i + m + r + 1) := ⟨i + m, by omega⟩
  have hpq : p.val ≤ q.val := Nat.le_add_right i m
  have capH {k k' : ℕ} {a : Fin (k + 1)} {a' : Fin (k' + 1)} (hk : k = k') (ha : a.val = a'.val) :
      HEq (kernelClass (capCoherent w N k a)) (kernelClass (capCoherent w N k' a')) := by
    subst hk; rw [Fin.ext ha]
  have cupH {k k' : ℕ} {a : Fin (k + 1)} {a' : Fin (k' + 1)} (hk : k = k') (ha : a.val = a'.val) :
      HEq (kernelClass (cupCoherent w N k a)) (kernelClass (cupCoherent w N k' a')) := by
    subst hk; rw [Fin.ext ha]
  have crossH {k k' : ℕ} {t : Fin 4} {a : Fin (k + 1)} {a' : Fin (k' + 1)} (hk : k = k')
      (ha : a.val = a'.val) : HEq (kernelClass (crossingCoherent w N t k a))
        (kernelClass (crossingCoherent w N t k' a')) := by
    subst hk; rw [Fin.ext ha]
  rcases s with _ | _ | l <;> rcases s' with _ | _ | l'
  · refine heq_comp_of_eq (composeClasses_eq_composeClasses hn₂ hn₂
      (f := capCoherent w N _ _) (g := capCoherent w N _ _)
      (f' := capCoherent w N _ _) (g' := capCoherent w N _ _)
      ((forall_prop_of_true hn).2 <| (forall_prop_of_true hN).2 <|
        nonempty_iso_congr (kernelComp_congr rfl rfl) (kernelComp_congr rfl rfl) <|
          nonempty_capKernel_capKernel hn hn₂ hN w p q hpq))
      ((cast_heq _ _).trans (capH ?_ ?_)) ((cast_heq _ _).trans (capH ?_ ?_))
      ((cast_heq _ _).trans (capH ?_ ?_)) ((cast_heq _ _).trans (capH ?_ ?_)) ?_ ?_ ?_ ?_ ?_ ?_
    all_goals (simp [Shape.top, Shape.bot, p, q]; try omega)
  · refine heq_comp_of_eq (composeClasses_eq_composeClasses hn hN
      (f := capCoherent w N _ _) (g := cupCoherent w N _ _)
      (f' := cupCoherent w N _ _) (g' := capCoherent w N _ _)
      ((forall_prop_of_true hn₂).2 <| (forall_prop_of_true hn₂).2 <|
        nonempty_iso_congr (kernelComp_congr rfl rfl) (kernelComp_congr rfl rfl) <|
          nonempty_capKernel_cupKernel hn hn₂ hN w p q hpq))
      ((cast_heq _ _).trans (capH ?_ ?_)) ((cast_heq _ _).trans (cupH ?_ ?_))
      ((cast_heq _ _).trans (cupH ?_ ?_)) ((cast_heq _ _).trans (capH ?_ ?_)) ?_ ?_ ?_ ?_ ?_ ?_
    all_goals (simp [Shape.top, Shape.bot, p, q]; try omega)
  · refine heq_comp_of_eq (composeClasses_eq_composeClasses hn₂ hN
      (f := capCoherent w N _ _) (g := crossingCoherent w N _ _ _)
      (f' := crossingCoherent w N _ _ _) (g' := capCoherent w N _ _)
      ((forall_prop_of_true hn₂).2 <| (forall_prop_of_true hN).2 <|
        nonempty_iso_congr (kernelComp_congr rfl rfl) (kernelComp_congr rfl rfl) <|
          nonempty_capKernel_crossingKernel_right hn₂ hN l' hpq))
      ((cast_heq _ _).trans (capH ?_ ?_)) ((cast_heq _ _).trans (crossH ?_ ?_))
      ((cast_heq _ _).trans (crossH ?_ ?_)) ((cast_heq _ _).trans (capH ?_ ?_)) ?_ ?_ ?_ ?_ ?_ ?_
    all_goals (simp [Shape.top, Shape.bot, p, q]; try omega)
  · refine heq_comp_of_eq (composeClasses_eq_composeClasses hN hn
      (f := cupCoherent w N _ _) (g := capCoherent w N _ _)
      (f' := capCoherent w N _ _) (g' := cupCoherent w N _ _)
      ((forall_prop_of_true hn₂).2 <| (forall_prop_of_true hn₂).2 <|
        nonempty_iso_congr (kernelComp_congr rfl rfl) (kernelComp_congr rfl rfl) <|
          nonempty_cupKernel_capKernel hn hn₂ hN w p q hpq))
      ((cast_heq _ _).trans (cupH ?_ ?_)) ((cast_heq _ _).trans (capH ?_ ?_))
      ((cast_heq _ _).trans (capH ?_ ?_)) ((cast_heq _ _).trans (cupH ?_ ?_)) ?_ ?_ ?_ ?_ ?_ ?_
    all_goals (simp [Shape.top, Shape.bot, p, q]; try omega)
  · refine heq_comp_of_eq (composeClasses_eq_composeClasses hn₂ hn₂
      (f := cupCoherent w N _ _) (g := cupCoherent w N _ _)
      (f' := cupCoherent w N _ _) (g' := cupCoherent w N _ _)
      ((forall_prop_of_true hN).2 <| (forall_prop_of_true hn).2 <|
        nonempty_iso_congr (kernelComp_congr rfl rfl) (kernelComp_congr rfl rfl) <|
          nonempty_cupKernel_cupKernel hn hn₂ hN w p q hpq))
      ((cast_heq _ _).trans (cupH ?_ ?_)) ((cast_heq _ _).trans (cupH ?_ ?_))
      ((cast_heq _ _).trans (cupH ?_ ?_)) ((cast_heq _ _).trans (cupH ?_ ?_)) ?_ ?_ ?_ ?_ ?_ ?_
    all_goals (simp [Shape.top, Shape.bot, p, q]; try omega)
  · refine heq_comp_of_eq (composeClasses_eq_composeClasses hN hn₂
      (f := cupCoherent w N _ _) (g := crossingCoherent w N _ _ _)
      (f' := crossingCoherent w N _ _ _) (g' := cupCoherent w N _ _)
      ((forall_prop_of_true hN).2 <| (forall_prop_of_true hn₂).2 <|
        nonempty_iso_congr (kernelComp_congr rfl rfl) (kernelComp_congr rfl rfl) <|
          nonempty_cupKernel_crossingKernel_right hn₂ hN l' hpq))
      ((cast_heq _ _).trans (cupH ?_ ?_)) ((cast_heq _ _).trans (crossH ?_ ?_))
      ((cast_heq _ _).trans (crossH ?_ ?_)) ((cast_heq _ _).trans (cupH ?_ ?_)) ?_ ?_ ?_ ?_ ?_ ?_
    all_goals (simp [Shape.top, Shape.bot, p, q]; try omega)
  · refine heq_comp_of_eq (composeClasses_eq_composeClasses hN hn₂
      (f := crossingCoherent w N _ _ _) (g := capCoherent w N _ _)
      (f' := capCoherent w N _ _) (g' := crossingCoherent w N _ _ _)
      ((forall_prop_of_true hn₂).2 <| (forall_prop_of_true hN).2 <|
        nonempty_iso_congr (kernelComp_congr rfl rfl) (kernelComp_congr rfl rfl) <|
          nonempty_crossingKernel_capKernel_right hn₂ hN l hpq))
      ((cast_heq _ _).trans (crossH ?_ ?_)) ((cast_heq _ _).trans (capH ?_ ?_))
      ((cast_heq _ _).trans (capH ?_ ?_)) ((cast_heq _ _).trans (crossH ?_ ?_)) ?_ ?_ ?_ ?_ ?_ ?_
    all_goals (simp [Shape.top, Shape.bot, p, q]; try omega)
  · refine heq_comp_of_eq (composeClasses_eq_composeClasses hn₂ hN
      (f := crossingCoherent w N _ _ _) (g := cupCoherent w N _ _)
      (f' := cupCoherent w N _ _) (g' := crossingCoherent w N _ _ _)
      ((forall_prop_of_true hN).2 <| (forall_prop_of_true hn₂).2 <|
        nonempty_iso_congr (kernelComp_congr rfl rfl) (kernelComp_congr rfl rfl) <|
          nonempty_crossingKernel_cupKernel_right hn₂ hN l hpq))
      ((cast_heq _ _).trans (crossH ?_ ?_)) ((cast_heq _ _).trans (cupH ?_ ?_))
      ((cast_heq _ _).trans (cupH ?_ ?_)) ((cast_heq _ _).trans (crossH ?_ ?_)) ?_ ?_ ?_ ?_ ?_ ?_
    all_goals (simp [Shape.top, Shape.bot, p, q]; try omega)
  · refine heq_comp_of_eq (composeClasses_eq_composeClasses hN hN
      (f := crossingCoherent w N _ _ _) (g := crossingCoherent w N _ _ _)
      (f' := crossingCoherent w N _ _ _) (g' := crossingCoherent w N _ _ _)
      ((forall_prop_of_true hN).2 <| (forall_prop_of_true hN).2 <|
        nonempty_iso_congr (kernelComp_congr rfl rfl) (kernelComp_congr rfl rfl) <|
          nonempty_crossingKernel_crossingKernel_right hn₂ hN l hpq l'))
      ((cast_heq _ _).trans (crossH ?_ ?_)) ((cast_heq _ _).trans (crossH ?_ ?_))
      ((cast_heq _ _).trans (crossH ?_ ?_)) ((cast_heq _ _).trans (crossH ?_ ?_)) ?_ ?_ ?_ ?_ ?_ ?_
    all_goals (simp [Shape.top, Shape.bot, p, q]; try omega)

/-- **The relations of classes hold in large ambient spaces.** -/
theorem eventualKernelRelations : EventualKernelRelations w where
  assoc {a b c d} f g k := by
    filter_upwards [Filter.eventually_ge_atTop (b + c)] with N hN
    obtain ⟨F, hF⟩ := exists_kernelClass_eq (f N)
    obtain ⟨G, hG⟩ := exists_kernelClass_eq (g N)
    obtain ⟨H, hH⟩ := exists_kernelClass_eq (k N)
    have hb : b ≤ N := by omega
    have hc : c ≤ N := by omega
    simp only [← hF, ← hG, ← hH, ← kernelClass_composeKernels]
    exact kernelClass_eq fun ha hd => nonempty_iso_congr
      (composeKernels_obj hb (composeKernels_obj hc rfl rfl) rfl)
      (composeKernels_obj hc rfl (composeKernels_obj hb rfl rfl))
      (nonempty_kernelComp_assoc _ _ _)
  one_conv {a b} f := by
    filter_upwards [Filter.eventually_ge_atTop b] with N hN
    obtain ⟨F, hF⟩ := exists_kernelClass_eq (f N)
    rw [← hF]
    exact composeClasses_eq_kernelClass hN fun ha => (forall_prop_of_true hN).2 <|
      nonempty_iso_congr (kernelComp_congr (unitKernel_obj hN) rfl) rfl
        (nonempty_kernelComp_diagonalSheaf_left _ 2 w _ (F ha hN).property)
  conv_one {a b} f := by
    filter_upwards [Filter.eventually_ge_atTop a] with N hN
    obtain ⟨F, hF⟩ := exists_kernelClass_eq (f N)
    rw [← hF]
    exact composeClasses_eq_kernelClass hN <| (forall_prop_of_true hN).2 fun hb =>
      nonempty_iso_congr (kernelComp_congr rfl (unitKernel_obj hN)) rfl
        (nonempty_kernelComp_diagonalSheaf_right _ 2 w _ (F hN hb).property)
  interchange := eventually_interchange
  zigzag k i hi := by
    filter_upwards [Filter.eventually_ge_atTop (k + 2)] with N hN
    exact ⟨composeClasses_eq_kernelClass hN fun ha => (forall_prop_of_true ha).2 <|
        nonempty_iso_congr (kernelComp_congr rfl rfl) (unitKernel_obj ha)
          (nonempty_cupKernel_conv_capKernel ha hN w hi).1,
      composeClasses_eq_kernelClass hN fun ha => (forall_prop_of_true ha).2 <|
        nonempty_iso_congr (kernelComp_congr rfl rfl) (unitKernel_obj ha)
          (nonempty_cupKernel_conv_capKernel ha hN w hi).2⟩
  curl k i hi t ht := by
    filter_upwards [Filter.eventually_ge_atTop (k + 2)] with N hN
    constructor <;> rw [← kernelClass_composeKernels] <;>
      refine composeClasses_eq_kernelClass hN fun ha => (forall_prop_of_true ha).2 ?_
    · exact nonempty_iso_congr (kernelComp_congr rfl (composeKernels_obj hN rfl rfl))
        (unitKernel_obj ha) (nonempty_crossingKernel_curl ha hN i hi t ht).1
    · exact nonempty_iso_congr (kernelComp_congr rfl (composeKernels_obj hN rfl rfl))
        (unitKernel_obj ha) (nonempty_crossingKernel_curl ha hN i hi t ht).2
  pitchfork k i hi z x o := by
    filter_upwards [Filter.eventually_ge_atTop (k + 2)] with N hN
    exact ⟨composeClasses_eq_composeClasses hN hN fun ha => (forall_prop_of_true hN).2 <|
        nonempty_iso_congr (kernelComp_congr rfl rfl) (kernelComp_congr rfl rfl)
          (nonempty_crossingKernel_pitchfork hi ha hN z x o).1,
      composeClasses_eq_composeClasses hN hN <| (forall_prop_of_true hN).2 fun ha =>
        nonempty_iso_congr (kernelComp_congr rfl rfl) (kernelComp_congr rfl rfl)
          (nonempty_crossingKernel_pitchfork hi ha hN z x o).2⟩
  reidemeisterTwo k i x y o := by
    filter_upwards [Filter.eventually_ge_atTop (k + 2)] with N hN
    exact composeClasses_eq_kernelClass hN <| (forall_prop_of_true hN).2 <|
      (forall_prop_of_true hN).2 <| nonempty_iso_congr (kernelComp_congr rfl rfl)
        (unitKernel_obj hN) (nonempty_crossingKernel_reidemeisterTwo (by omega) hN i x y o)
  reidemeisterThree k i hi x y z o := by
    filter_upwards [Filter.eventually_ge_atTop (k + 2)] with N hN
    simp only [← kernelClass_composeKernels]
    exact kernelClass_eq <| (forall_prop_of_true hN).2 <| (forall_prop_of_true hN).2 <|
      nonempty_iso_congr (composeKernels_obj hN rfl (composeKernels_obj hN rfl rfl))
        (composeKernels_obj hN rfl (composeKernels_obj hN rfl rfl))
        (nonempty_crossingKernel_reidemeisterThree (by omega) hN i hi x y z o)

end CautisKamnitzer

end
