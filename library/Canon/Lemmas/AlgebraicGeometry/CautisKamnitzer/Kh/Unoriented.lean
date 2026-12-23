/-
The kernel of a tangle diagram is the unoriented kernel, shifted and twisted by the numbers of
right- and left-handed crossings.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.Assembly
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.KernelConvolution
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SingleTwist

/-!
# The unoriented kernel of a tangle diagram

The unoriented kernel of a crossing depends on the picture alone: it is `O_Z` for the types 1 and
3 and `O_Z ⊗ E^∨ ⊗ E'{1}` for the types 2 and 4.  The kernel of a crossing is this one shifted by
its sign and twisted by `-1` if it is positive and by `2` if negative, and shifts and twists come
out of convolutions.  So the cohomology of the kernel of a diagram without ends is that of its
unoriented kernel with the two gradings moved, and it is enough to compare the latter, on the
lines of constant height `i - j`, with the bracket.

## Main results

* `CautisKamnitzer.unorientedKernel`
* `CautisKamnitzer.nonempty_tangleKernel_iso_shiftTwist`
* `CautisKamnitzer.hasBracketCohomology_of_unoriented`
* `CautisKamnitzer.subsingleton_bracketHomology_of_neg`
-/

open CategoryTheory Limits AlgebraicGeometry GradedRingDiagram

open ZeroObject

open scoped Manifold

noncomputable section

namespace CautisKamnitzer

open Diagram Diagram.Layered

variable (w : Fin 2 → ℤ) {N : ℕ}

/-- The kernel of a crossing without regard to directions. -/
def unorientedCrossingKernel {a : ℕ} (ha₂ : a + 2 ≤ N) (l : Fin 4) (i : Fin (a + 1)) :
    DerivedCategory ((chartDiagram ha₂ 2 w).prod (chartDiagram ha₂ 2 w)).Modules :=
  match l with
  | 0 => shiftedSheaf (crossingSheaf 2 w ha₂ i) 0 0
  | 1 => shiftedSheaf (twistedCrossingSheaf 2 w ha₂ i) 0 1
  | 2 => shiftedSheaf (crossingSheaf 2 w ha₂ i) 0 0
  | 3 => shiftedSheaf (twistedCrossingSheaf 2 w ha₂ i) 0 1

/-- The composite of the unoriented kernels along a diagram. -/
def unorientedKernel {u v : List Bool} (D : TangleDiagram u v) (N : ℕ) (hv : v.length ≤ N)
    (hu : u.length ≤ N) :
    DerivedCategory ((chartDiagram hv 2 w).prod (chartDiagram hu 2 w)).Modules :=
  composedKernel w (fun l _ ha₂ i => unorientedCrossingKernel w ha₂ l i) D hv hu

/-- The twist of a crossing with a given sign, relative to its unoriented kernel. -/
def signTwist (ε : ℤ) : ℤ :=
  if ε = 1 then -1 else 2

/-- The sign of a crossing of a given type: the types 1 and 4 are positive. -/
def typeSign : Fin 4 → ℤ
  | 0 => 1
  | 1 => -1
  | 2 => -1
  | 3 => 1

theorem typeSign_crossingType (x y o : Bool) :
    typeSign (crossingType x y o) = if (x == y) == o then 1 else -1 := by
  cases x <;> cases y <;> cases o <;> rfl

/-- A sheaf in two degrees and twists. -/
theorem nonempty_shiftedSheaf_iso {P : Type} [Preorder P] {X : GradedRingDiagram P} (M : X.Modules)
    {m k k' s t : ℤ} (hs : s = -m) (ht : k' + t = k) :
    Nonempty (shiftedSheaf M m k ≅ (X.shiftTwist s t).obj (shiftedSheaf M 0 k')) :=
  ⟨X.derivedTwistSingleShiftIso M m k ≪≫
    ((X.shiftTwistAddIso (s := 0) (m := k') (show 0 + s = -m by omega) ht).app
      ((DerivedCategory.singleFunctor X.Modules 0).obj M)).symm ≪≫
    (X.shiftTwist s t).mapIso ((X.derivedTwist k').mapIso ((shiftFunctorZero _ ℤ).app _))⟩

/-- **The kernel of a crossing is its unoriented one, shifted and twisted by its sign.** -/
theorem nonempty_crossingKernel_iso {a : ℕ} (ha₂ : a + 2 ≤ N) (l : Fin 4) (i : Fin (a + 1)) :
    Nonempty (crossingKernel w ha₂ l i ≅
      (shiftTwist _ (typeSign l) (signTwist (typeSign l))).obj
        (unorientedCrossingKernel w ha₂ l i)) := by
  fin_cases l <;> exact nonempty_shiftedSheaf_iso _ (by decide) (by decide)

/-- Two values, the second to be shifted by `s` and twisted by `t`. -/
abbrev IsMoved (s t : ℤ) {a b : ℕ}
    (x y : ∀ (ha : a ≤ N) (hb : b ≤ N),
      DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules) : Prop :=
  ∀ ha hb, Nonempty (x ha hb ≅ (shiftTwist _ s t).obj (y ha hb))

/-- Renaming the numbers of ends keeps the relation. -/
theorem isMoved_cast {s t : ℤ} {a b a' b' : ℕ} (ha : a = a') (hb : b = b')
    {x y : ∀ (ha : a ≤ N) (hb : b ≤ N),
      DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules}
    (h : IsMoved w s t x y) :
    IsMoved w s t
      (cast (congrArg₂ (fun a b => ∀ (ha : a ≤ N) (hb : b ≤ N),
        DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules) ha hb) x)
      (cast (congrArg₂ (fun a b => ∀ (ha : a ≤ N) (hb : b ≤ N),
        DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules) ha hb) y) := by
  subst ha hb
  exact h

/-- Equal values are related by no shift and no twist. -/
theorem isMoved_refl {a b : ℕ}
    (x : ∀ (ha : a ≤ N) (hb : b ≤ N),
      DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules) :
    IsMoved w 0 0 x x := fun _ _ =>
  ⟨((shiftTwistZeroIso _).app _).symm⟩

/-- The values of a sequence of layers for given kernels of the crossings. -/
abbrev layersKernel
    (T : ∀ (_ : Fin 4) (a : ℕ) (ha₂ : a + 2 ≤ N) (_ : Fin (a + 1)),
      DerivedCategory ((chartDiagram ha₂ 2 w).prod (chartDiagram ha₂ 2 w)).Modules)
    (u : List Bool) (ls : List TangleLayer) (v : List Bool) (h : IsTanglePath u ls v) :
    ∀ (ha : v.length ≤ N) (hb : u.length ≤ N),
      DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules :=
  TangleDiagram.pathValue (K := fun a b => ∀ (ha : a ≤ N) (hb : b ≤ N),
      DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules)
    (fun _ ha _ => (DerivedCategory.singleFunctor _ 0).obj (diagonalSheaf ha 2 w))
    (fun {_ b _} Q P ha hc =>
      if hb : b ≤ N then
        letI := wordOrder b
        ((convolution (chartDiagram ha 2 w) (chartDiagram hb 2 w) (chartDiagram hc 2 w)).obj
          (Q hb hc)).obj (P ha hb)
      else 0)
    (fun _ i ha ha₂ => capKernel w ha ha₂ i)
    (fun _ i ha₂ ha => cupKernel w ha₂ ha i)
    (fun l a i ha₂ _ => T l a ha₂ i) u ls v h

/-- The sum of the twists of the crossings of a sequence of layers. -/
abbrev layersTwist (ls : List TangleLayer) : ℤ :=
  ((ls.flatMap layerSigns).map signTwist).sum

/-- The sum of the signs of the crossings of a sequence of layers. -/
abbrev layersShift (ls : List TangleLayer) : ℤ :=
  (ls.flatMap layerSigns).sum

/-- **Shifts and twists of the crossings come out of the composite.** -/
theorem isMoved_layersKernel : ∀ (u : List Bool) (ls : List TangleLayer) (v : List Bool)
    (h : IsTanglePath u ls v), IsMoved w (layersShift ls) (layersTwist ls)
      (layersKernel w (fun l _ ha₂ i => crossingKernel (N := N) w ha₂ l i) u ls v h)
      (layersKernel w (fun l _ ha₂ i => unorientedCrossingKernel (N := N) w ha₂ l i) u ls v h)
  | u, [], _, h => by
    simp only [layersKernel, TangleDiagram.pathValue]
    exact isMoved_cast w (congrArg List.length h) rfl (isMoved_refl w _)
  | _, l :: ls, v, h => by
    simp only [layersKernel, TangleDiagram.pathValue]
    refine isMoved_cast w rfl (congrArg List.length h.1).symm ?_
    intro ha hc
    dsimp only
    by_cases hb : (l.cod opposite PEmpty.elim).length ≤ N
    · simp only [dif_pos hb]
      have hl : IsMoved w (layerSigns l).sum ((layerSigns l).map signTwist).sum
          (TangleDiagram.layerValue (K := fun a b => ∀ (ha : a ≤ N) (hb : b ≤ N),
              DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules)
            (fun _ i ha ha₂ => capKernel w ha ha₂ i) (fun _ i ha₂ ha => cupKernel w ha₂ ha i)
            (fun l a i ha₂ _ => crossingKernel w ha₂ l i) l)
          (TangleDiagram.layerValue (K := fun a b => ∀ (ha : a ≤ N) (hb : b ≤ N),
              DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules)
            (fun _ i ha ha₂ => capKernel w ha ha₂ i) (fun _ i ha₂ ha => cupKernel w ha₂ ha i)
            (fun l a i ha₂ _ => unorientedCrossingKernel w ha₂ l i) l) := by
        obtain ⟨p, f | x | x | ⟨x, y, o⟩, q⟩ := l
        · exact f.elim
        · rw [TangleDiagram.layerValue, TangleDiagram.layerValue]
          exact isMoved_cast w (TangleDiagram.length_append_nil p q).symm
            (TangleDiagram.length_append_pair p q (opposite x) x).symm (isMoved_refl w _)
        · rw [TangleDiagram.layerValue, TangleDiagram.layerValue]
          exact isMoved_cast w (TangleDiagram.length_append_pair p q x (opposite x)).symm
            (TangleDiagram.length_append_nil p q).symm (isMoved_refl w _)
        · rw [TangleDiagram.layerValue, TangleDiagram.layerValue]
          refine isMoved_cast w (TangleDiagram.length_append_pair p q y x).symm
            (TangleDiagram.length_append_pair p q x y).symm ?_
          intro ha₂ _
          simp only [layerSigns, List.sum_singleton, List.map_cons, List.map_nil,
            ← typeSign_crossingType]
          exact nonempty_crossingKernel_iso w ha₂ _ _
      obtain ⟨e₁⟩ := hl hb hc
      obtain ⟨e₂⟩ := isMoved_layersKernel _ ls v h.2 ha hb
      refine ⟨((kernelConvolution ha hb hc 2 w).mapIso e₁).app _ ≪≫
        ((kernelConvolution ha hb hc 2 w).obj _).mapIso e₂ ≪≫
        kernelShiftTwistLeftIso ha hb hc 2 w _ _ _ _ ≪≫
        (shiftTwist _ _ _).mapIso (kernelShiftTwistRightIso ha hb hc 2 w _ _ _ _) ≪≫
        ((shiftTwistAddIso _ ?_ ?_).app _)⟩
      · simp [layersShift]; ring
      · simp [layersTwist]; ring
    · simp only [dif_neg hb]
      exact ⟨(isZero_zero _).iso (Functor.map_isZero _ (isZero_zero _))⟩

/-- **The kernel of a diagram is its unoriented kernel, shifted and twisted.** -/
theorem nonempty_tangleKernel_iso_shiftTwist {u v : List Bool} (D : TangleDiagram u v)
    (hv : v.length ≤ N) (hu : u.length ≤ N) :
    Nonempty (tangleKernel w D N hv hu ≅
      (shiftTwist _ ((numPositive D : ℤ) - numNegative D)
        (2 * (numNegative D : ℤ) - numPositive D)).obj (unorientedKernel w D N hv hu)) := by
  have key : ∀ l : List ℤ, (∀ ε ∈ l, ε = 1 ∨ ε = -1) →
      l.sum = (l.count 1 : ℤ) - l.count (-1) ∧
        (l.map signTwist).sum = 2 * (l.count (-1) : ℤ) - l.count 1 := by
    intro l hl
    induction l with
    | nil => simp
    | cons ε l ih =>
      obtain ⟨h₁, h₂⟩ := ih fun e he => hl e (List.mem_cons_of_mem _ he)
      rcases hl ε (List.mem_cons_self ..) with rfl | rfl <;>
        simp [h₁, h₂, signTwist] <;> constructor <;> ring
  obtain ⟨h₁, h₂⟩ := key (D.1.flatMap layerSigns) fun ε hε => by
    obtain ⟨⟨p, f | x | x | ⟨x, y, o⟩, q⟩, -, hl⟩ := List.mem_flatMap.1 hε
    · exact f.elim
    · simp [layerSigns] at hl
    · simp [layerSigns] at hl
    · simp only [layerSigns, List.mem_singleton] at hl
      split_ifs at hl <;> simp [hl]
  have h := isMoved_layersKernel (N := N) w u D.1 v D.2 hv hu
  rw [layersShift, layersTwist, h₁, h₂] at h
  exact h

/-- The site of weight `j` at which the cohomology of the point is read. -/
abbrev weightSite (N : ℕ) (j : ℤ) :
    ((chartDiagram (Nat.zero_le N) 2 w).prod (chartDiagram (Nat.zero_le N) 2 w)).Site :=
  ⟨(⟨Finset.univ, Finset.univ_nonempty⟩, ⟨Finset.univ, Finset.univ_nonempty⟩), j⟩

/-- The cohomology of a shifted and twisted object of the point. -/
theorem nonempty_bigradedCohomology_shiftTwist
    (K : DerivedCategory
      ((chartDiagram (Nat.zero_le N) 2 w).prod (chartDiagram (Nat.zero_le N) 2 w)).Modules)
    (s t i j : ℤ) :
    Nonempty (bigradedCohomology w ((shiftTwist _ s t).obj K) i j ≃ₗ[ℂ]
      bigradedCohomology w K (i + s) (j - t)) := by
  obtain ⟨e⟩ := DerivedCategory.nonempty_homology_mapDerivedCategory_iso
    (((chartDiagram (Nat.zero_le N) 2 w).prod (chartDiagram (Nat.zero_le N) 2 w)).twist t) (K⟦s⟧) i
  let e' := e ≪≫ Functor.mapIso _
    (((DerivedCategory.homologyFunctor _ 0).shiftIso s i (i + s) (add_comm s i)).app K)
  exact ⟨((evaluation _ _).obj (weightSite w N j)).mapIso
      ((ObjectProperty.ι _).mapIso e') |>.toLinearEquiv⟩

/-- **It is enough that the unoriented kernel computes the bracket on the lines of one height.** -/
theorem hasBracketCohomology_of_unoriented
    (h : ∀ (D : TangleDiagram [] []) (N : ℕ), D.width ≤ N → ∀ i j : ℤ,
      Nonempty (bigradedCohomology ![2, 0]
        (unorientedKernel ![2, 0] D N (Nat.zero_le N) (Nat.zero_le N)) i j ≃ₗ[ℂ]
          KhovanovB.bracketHomology ℂ (Sliced.toPD D.toSliced) (i - j) (-j))) :
    HasBracketCohomology := by
  intro D N hN i j
  obtain ⟨e⟩ := nonempty_tangleKernel_iso_shiftTwist ![2, 0] D (Nat.zero_le N) (Nat.zero_le N)
  obtain ⟨f⟩ := nonempty_bigradedCohomology_shiftTwist ![2, 0]
    (unorientedKernel ![2, 0] D N (Nat.zero_le N) (Nat.zero_le N))
    ((numPositive D : ℤ) - numNegative D) (2 * (numNegative D : ℤ) - numPositive D) i j
  obtain ⟨g⟩ := h D N hN (i + ((numPositive D : ℤ) - numNegative D))
    (j - (2 * (numNegative D : ℤ) - numPositive D))
  have g' : bigradedCohomology ![2, 0]
      ((shiftTwist _ _ _).obj (unorientedKernel ![2, 0] D N (Nat.zero_le N) (Nat.zero_le N))) i j
        ≃ₗ[ℂ] _ := f.trans g
  rw [show i + ((numPositive D : ℤ) - numNegative D) -
      (j - (2 * (numNegative D : ℤ) - numPositive D)) = i - j + numNegative D by ring,
    show -(j - (2 * (numNegative D : ℤ) - numPositive D)) =
      -j - numPositive D + 2 * numNegative D by ring] at g'
  exact ⟨(((evaluation _ _).obj (weightSite ![2, 0] N j)).mapIso
      ((ObjectProperty.ι _).mapIso
        ((DerivedCategory.homologyFunctor _ i).mapIso e))).toLinearEquiv.trans g'⟩

/-- Nothing of the bracket is in negative height. -/
theorem subsingleton_bracketHomology_of_neg (P : PD) {i j : ℤ} (hi : i < 0) :
    Subsingleton (KhovanovB.bracketHomology ℂ P i j) := by
  have h : KhovanovB.bracketPiece ℂ P i j = ⊥ := by
    rw [eq_bot_iff]
    intro f hf
    rw [Submodule.mem_bot]
    funext x
    by_contra hx
    have := (hf x hx).1
    simp [KhovanovB.EnhancedState.height] at this
    omega
  refine ⟨fun a b => ?_⟩
  induction a using Submodule.Quotient.induction_on with
  | _ a => induction b using Submodule.Quotient.induction_on with
    | _ b =>
      have ha : a = 0 := Subtype.ext ((Submodule.mem_bot ℂ).1 (h ▸ a.2.2))
      have hb : b = 0 := Subtype.ext ((Submodule.mem_bot ℂ).1 (h ▸ b.2.2))
      rw [ha, hb]

end CautisKamnitzer

end
