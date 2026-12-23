import Canon.Lemmas.FiniteTypeFoundations.Diagrams.PairingLinks
import Canon.Lemmas.FiniteTypeFoundations.Join.JoinSeries
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.TKernel

/-!
# Joining the parts of a composite

A composite of two presentations is made of the upper part, `g` clasps and the lower part. Its
new circles `r±` have two pieces each, every other component is a component of a part. So the
joined lift is the pairing of the three lifts, their outer colours renamed, with the series `λ`
of the new circles.

## Main definitions and results

* `CompositeKernel.pieces`: the pieces of the components of a composite.
* `CompositeKernel.middleKernel`: the series `λ` of the new circles.
* `CompositeKernel.ofOpenSeries_joinPlainSeries`: the joined lift as one pairing.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi

namespace CompositeKernel

variable {g f h : ℕ} {K J : Type}

/-- The components of the upper part, of the clasps and of the lower part. -/
abbrev Parts (g f h : ℕ) (K J : Type) :=
  (ArcIndex h g ⊕ J) ⊕ (ArcIndex g g ⊕ (ArcIndex g f ⊕ K))

/-- The components of a part that stay: the outer arcs and the two links. -/
abbrev Kept (f h : ℕ) (K J : Type) :=
  ArcIndex h f ⊕ (K ⊕ J)

/-- The arcs that become pieces of the new circles: the top arcs of the lower part, the bottom
arcs of the upper part and the arcs of the clasps. -/
abbrev Middle (g : ℕ) :=
  (Fin g ⊕ Fin g) ⊕ ArcIndex g g

/-- The components of a composite: the arcs, the new circles `r₊` (the first index `0`) and `r₋`,
and the two links. -/
abbrev Components (g f h : ℕ) (K J : Type) :=
  ArcIndex h f ⊕ ((Fin 2 × Fin g) ⊕ (K ⊕ J))

/-- The component of the parts that a component kept is. -/
def keptPiece : Kept f h K J → Parts g f h K J :=
  Sum.elim (Sum.elim (fun i => Sum.inl (Sum.inl (Sum.inl i)))
      fun j => Sum.inr (Sum.inr (Sum.inl (Sum.inr j))))
    (Sum.elim (fun a => Sum.inr (Sum.inr (Sum.inr a))) fun b => Sum.inl (Sum.inr b))

/-- The component of the parts that a middle arc is. -/
def middlePiece : Middle g → Parts g f h K J :=
  Sum.elim (Sum.elim (fun i => Sum.inr (Sum.inr (Sum.inl (Sum.inl i))))
      fun i => Sum.inl (Sum.inl (Sum.inr i)))
    fun t => Sum.inr (Sum.inl t)

/-- The components of the parts as those that stay and the middle arcs. -/
def splitParts (g f h : ℕ) (K J : Type) : Parts g f h K J ≃ Kept f h K J ⊕ Middle g where
  toFun := Sum.elim
    (Sum.elim (Sum.elim (fun i => Sum.inl (Sum.inl (Sum.inl i)))
        fun i => Sum.inr (Sum.inl (Sum.inr i)))
      fun b => Sum.inl (Sum.inr (Sum.inr b)))
    (Sum.elim (fun t => Sum.inr (Sum.inr t))
      (Sum.elim (Sum.elim (fun i => Sum.inr (Sum.inl (Sum.inl i)))
          fun j => Sum.inl (Sum.inl (Sum.inr j)))
        fun a => Sum.inl (Sum.inr (Sum.inl a))))
  invFun := Sum.elim keptPiece middlePiece
  left_inv := by rintro (((i | i) | b) | (t | ((i | j) | a))) <;> rfl
  right_inv := by rintro (((i | j) | (a | b)) | ((i | i) | t)) <;> rfl

/-- The piece of a new circle outside the clasps. -/
def outerEnd (p : Fin 2 × Fin g) : Middle g :=
  if p.1 = 0 then Sum.inl (Sum.inr p.2) else Sum.inl (Sum.inl p.2)

/-- The piece of a new circle in the clasps. -/
def claspEnd (p : Fin 2 × Fin g) : Middle g :=
  if p.1 = 0 then Sum.inr (Sum.inl p.2) else Sum.inr (Sum.inr p.2)

/-- The components of a composite as kept ones and new circles. -/
def mergeColours : Kept f h K J ⊕ (Fin 2 × Fin g) → Components g f h K J :=
  Sum.elim (Sum.map id Sum.inr) (Sum.inr ∘ Sum.inl)

/-- The pieces of the components of a composite. -/
def pieces : Components g f h K J → List (Parts g f h K J) :=
  Sum.elim (fun a => [keptPiece (Sum.inl a)])
    (Sum.elim (fun p => [middlePiece (outerEnd p), middlePiece (claspEnd p)])
      fun x => [keptPiece (Sum.inr x)])

/-- Every component has one or two pieces. -/
theorem length_pieces (x : Components g f h K J) :
    (∃ y, pieces x = [y]) ∨ ∃ a b, pieces x = [a, b] := by
  rcases x with a | p | x
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr ⟨_, _, rfl⟩
  · exact Or.inl ⟨_, rfl⟩

/-- The colours of the series `λ` of a new circle. -/
def circleColours (p : Fin 2 × Fin g) : Colour 3 → (Fin 2 × Fin g) ⊕ Middle g :=
  ![Sum.inr (outerEnd p), Sum.inr (claspEnd p), Sum.inl p]

/-- The product of the series `λ` of the new circles. -/
def middleKernel (g : ℕ) : JacobiSeries ℚ ((Fin 2 × Fin g) ⊕ Middle g) :=
  ∏ p, JacobiSeries.recolour ℚ (circleColours p) bchOpen

/-- In `λ(x, y; r)` no strut joins two of `x` and `y`. -/
theorem bchOpen_mem_substantial : bchOpen ∈ JacobiSeries.substantial ℚ ({0, 1} : Set (Colour 3)) := by
  classical
  let e : Colour 3 ≃ Fin 1 ⊕ Fin 2 :=
    { toFun := ![Sum.inr 0, Sum.inr 1, Sum.inl 0]
      invFun := Sum.elim (fun _ => 2) ![0, 1]
      left_inv := by intro i; fin_cases i <;> rfl
      right_inv := by rintro (i | i) <;> fin_cases i <;> rfl }
  set M : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℚ :=
    Matrix.fromBlocks 0 (Matrix.of fun _ _ => 1) (Matrix.of fun _ _ => 1) 0 with hM
  have hsub : M.submatrix e e = bchMatrix := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hM, e, bchMatrix]
  have h : IsGaussianAlong M (JacobiSeries.recolour ℚ (Sum.map (id : Empty → Empty) e)
      (JacobiSeries.recolour ℚ Sum.inr bchOpen)) :=
    IsGaussianAlong.recolour id e (by rw [hsub]; exact TKernel.isGaussianAlong_bchOpen)
  have h' := JacobiSeries.recolour_mem_substantial
    (Sum.elim (Sum.elim Empty.elim fun _ => 2) ![0, 1] : (Empty ⊕ Fin 1) ⊕ Fin 2 → Colour 3)
    (T' := ({0, 1} : Set (Colour 3))) (by
      rintro ((x | x) | x) hx
      · exact x.elim
      · rcases hx with hx | hx <;> exact absurd (show (2 : Fin 3) = _ from hx) (by decide)
      · exact ⟨x, rfl⟩) (isGaussianAlong_zero_iff.mp (isGaussianAlong_block h))
  simp only [JacobiSeries.recolour_recolour_apply] at h'
  have hid : Sum.elim (Sum.elim Empty.elim fun _ => 2) ![0, 1] ∘ (Equiv.sumAssoc Empty (Fin 1)
      (Fin 2)).symm ∘ Sum.map (id : Empty → Empty) e ∘ Sum.inr = (id : Colour 3 → Colour 3) := by
    funext i
    fin_cases i <;> rfl
  rwa [hid, JacobiSeries.recolour_id_apply] at h'

/-- The series `λ` of the new circles join no two middle arcs by a strut. -/
theorem middleKernel_mem_substantial (g : ℕ) :
    middleKernel g ∈ JacobiSeries.substantial ℚ (Set.range Sum.inr) := by
  refine Finset.prod_induction _ (fun x => x ∈ JacobiSeries.substantial ℚ (Set.range Sum.inr))
    (fun _ _ ha hb => JacobiSeries.mul_mem_substantial ha hb) (JacobiSeries.one_mem_substantial _)
    fun p _ => JacobiSeries.recolour_mem_substantial _ ?_ bchOpen_mem_substantial
  rintro i ⟨m, hm⟩
  fin_cases i <;> simp [circleColours] at hm ⊢

/-- A product of exponentials of single struts is the exponential of their sum. -/
theorem linksSeries_eq_prod {D G : Type} [Fintype G] (v : G → D) :
    JacobiSeries.linksSeries ℚ v = ∏ i, GradedCompletion.exp
      (GradedCompletion.ofHomogeneous (DiagramSpace.degreePart ℚ (D ⊕ G)) 1
        ⟨DiagramSpace.strut ℚ (Sum.inl (v i)) (Sum.inr i),
          DiagramSpace.strut_mem_degreePart _ _⟩) := by
  classical
  set F : G → DiagramSpace.degreePart ℚ (D ⊕ G) 1 := fun i =>
    ⟨DiagramSpace.strut ℚ (Sum.inl (v i)) (Sum.inr i), DiagramSpace.strut_mem_degreePart _ _⟩
  have key : ∀ s : Finset G, GradedCompletion.exp (GradedCompletion.ofHomogeneous _ 1 (∑ i ∈ s, F i))
      = ∏ i ∈ s, GradedCompletion.exp (GradedCompletion.ofHomogeneous _ 1 (F i)) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp [GradedCompletion.exp_zero]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, map_add, GradedCompletion.exp_add
        (by rw [GradedCompletion.component_ofHomogeneous, if_neg zero_ne_one])
        (by rw [GradedCompletion.component_ofHomogeneous, if_neg zero_ne_one]) (Commute.all _ _),
        ih]
  rw [← key]
  refine congrArg (fun z => GradedCompletion.exp (GradedCompletion.ofHomogeneous _ 1 z))
    (Subtype.ext ?_)
  simp [F, DiagramSpace.linkStruts]

variable [Fintype K] [Fintype J] [DecidableEq K] [DecidableEq J]

omit [DecidableEq K] [DecidableEq J] in
/-- The series that joins is the renaming struts times the series `λ`. -/
theorem kernelSeries_pieces :
    kernelSeries (pieces (g := g) (f := f) (h := h) (K := K) (J := J)) =
      JacobiSeries.recolour ℚ (Sum.map mergeColours (splitParts g f h K J).symm)
        (JacobiSeries.recolour ℚ (Sum.map Sum.inl Sum.inl)
            (JacobiSeries.linksSeries ℚ (id : Kept f h K J → Kept f h K J)) *
          JacobiSeries.recolour ℚ (Sum.map Sum.inr Sum.inr) (middleKernel g)) := by
  have hkept : ∀ x : Kept f h K J, siteSeries (mergeColours (g := g) (Sum.inl x)) [keptPiece x] =
      JacobiSeries.recolour ℚ (Sum.map mergeColours (splitParts g f h K J).symm)
        (JacobiSeries.recolour ℚ (Sum.map Sum.inl Sum.inl) (GradedCompletion.exp
          (GradedCompletion.ofHomogeneous (DiagramSpace.degreePart ℚ _) 1
            ⟨DiagramSpace.strut ℚ (Sum.inl x) (Sum.inr x),
              DiagramSpace.strut_mem_degreePart _ _⟩))) := fun x => by
    refine GradedCompletion.ext fun d => ?_
    simp only [siteSeries, JacobiSeries.recolour, GradedCompletion.component_map,
      GradedCompletion.component_exp_ofHomogeneous_one, map_smul, map_pow,
      DiagramSpace.recolour_strut, DiagramSpace.strut_comm (Sum.inr (keptPiece x))]
    rfl
  rw [map_mul, linksSeries_eq_prod, middleKernel, map_prod, map_prod, map_prod, map_prod,
    kernelSeries, Fintype.prod_sum_type (α₁ := ArcIndex h f) (α₂ := (Fin 2 × Fin g) ⊕ (K ⊕ J)),
    Fintype.prod_sum_type (α₁ := Fin 2 × Fin g) (α₂ := K ⊕ J), mul_left_comm,
    mul_comm (∏ p : Fin 2 × Fin g, siteSeries _ _)]
  refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun p _ => ?_)
  · rw [Fintype.prod_sum_type (α₁ := ArcIndex h f) (α₂ := K ⊕ J)]
    exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun a _ => hkept (Sum.inl a))
      (Finset.prod_congr rfl fun a _ => hkept (Sum.inr a))
  · simp only [JacobiSeries.recolour_recolour_apply]
    refine congrArg (fun u => JacobiSeries.recolour ℚ u bchOpen) (funext fun i => ?_)
    fin_cases i <;> rfl

variable (hc : IsJoining (skeletonKinds fun _ : Parts g f h K J => false)
  (skeletonKinds fun _ : Components g f h K J => false) pieces)

/-- **The joined lift of a composite** is the lifts paired with the series `λ`, the colours that
stay renamed. -/
theorem ofOpenSeries_joinPlainSeries
    (G : GradedCompletion.space
      (TangleSpace.degreePart ℚ (fun _ : Parts g f h K J => SiteKind.asterisk))) :
    ofOpenSeries (Components g f h K J) (joinPlainSeries hc G) =
      JacobiSeries.recolour ℚ mergeColours
        (JacobiSeries.pairing ℚ (Kept f h K J) (Fin 2 × Fin g) (Middle g)
          (JacobiSeries.recolour ℚ (splitParts g f h K J) (ofOpenSeries _ G))
          (middleKernel g)) := by
  set z := JacobiSeries.recolour ℚ (splitParts g f h K J) (ofOpenSeries _ G) with hz
  set P := JacobiSeries.recolour ℚ (Sum.map Sum.inl Sum.inl)
      (JacobiSeries.linksSeries ℚ (id : Kept f h K J → Kept f h K J)) *
    JacobiSeries.recolour ℚ (Sum.map Sum.inr Sum.inr) (middleKernel g) with hP
  have hY : JacobiSeries.recolour ℚ (Sum.inr : Parts g f h K J → Empty ⊕ Parts g f h K J)
      (ofOpenSeries _ G) = JacobiSeries.recolour ℚ (Sum.map id (splitParts g f h K J).symm)
        (JacobiSeries.recolour ℚ Sum.inr z) := by
    rw [hz, JacobiSeries.recolour_recolour_apply, JacobiSeries.recolour_recolour_apply]
    refine congrArg (fun u => JacobiSeries.recolour ℚ u _) (funext fun y => ?_)
    simp
  have hk : kernelSeries (pieces (g := g) (f := f) (h := h) (K := K) (J := J)) =
      JacobiSeries.recolour ℚ (Sum.map id (splitParts g f h K J).symm)
        (JacobiSeries.recolour ℚ (Sum.map mergeColours id) P) := by
    rw [kernelSeries_pieces, JacobiSeries.recolour_recolour_apply]
    refine congrArg (fun u => JacobiSeries.recolour ℚ u P) (funext fun x => ?_)
    rcases x with x | x <;> rfl
  have hfree := JacobiSeries.pairing_recolour_free (k := ℚ) (S := Kept f h K J ⊕ Middle g)
    (mergeColours (g := g) (f := f) (h := h) (K := K) (J := J)) (id : Empty → Empty) P
    (JacobiSeries.recolour ℚ Sum.inr z)
  rw [Sum.map_id_id, JacobiSeries.recolour_id_apply] at hfree
  have hren : JacobiSeries.recolour ℚ (JacobiSeries.renamedColours id)
      (JacobiSeries.recolour ℚ (Sum.inr : _ → Empty ⊕ (Kept f h K J ⊕ Middle g)) z) =
      JacobiSeries.recolour ℚ (Sum.map Sum.inr id) z := by
    rw [JacobiSeries.recolour_recolour_apply]
    refine congrArg (fun u => JacobiSeries.recolour ℚ u z) (funext fun x => ?_)
    rcases x with x | x <;> rfl
  have hfree' := JacobiSeries.pairing_recolour_free (k := ℚ) (S := Middle g)
    (Sum.inr : Kept f h K J → Empty ⊕ Kept f h K J) (id : Fin 2 × Fin g → Fin 2 × Fin g) z
    (middleKernel g)
  rw [Sum.map_id_id (α := Fin 2 × Fin g), JacobiSeries.recolour_id_apply] at hfree'
  rw [FiniteTypeFoundations.ofOpenSeries_joinPlainSeries hc length_pieces, hY, hk,
    JacobiSeries.pairing_recolour_injective (Equiv.injective _), hfree,
    JacobiSeries.pairing_comm P, hP,
    JacobiSeries.pairing_linksSeries_mul _ _ (middleKernel_mem_substantial g), hren, hfree']
  simp only [JacobiSeries.recolour_recolour_apply]
  refine congrArg (fun u => JacobiSeries.recolour ℚ u _) (funext fun x => ?_)
  rcases x with x | x <;> rfl

end CompositeKernel

end FiniteTypeFoundations

end
