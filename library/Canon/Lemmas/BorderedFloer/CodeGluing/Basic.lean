/-
Codes of bordered diagrams as pieces to be glued.
-/
import Canon.BorderedFloer.BorderedDiagram
import Canon.Lemmas.BorderedFloer.CurveTwist.Parts
import Canon.Lemmas.FloerAnalysis.HAT.CodeDarts

/-!
# Unions of faces of a bordered code

A set of corners that avoids the base point and is closed under passing to the next corner is the
union of the faces it meets.  So sums over sets of faces are sums over such sets of corners, and
the coefficients of the structure matrix are counts of them, sorted by their corners at the extra
point.  The search in the definition of an embedded disc is an induction principle for them.

## Main definitions

* `BorderedFloer.CodeGluing.IsFaceUnion`: unions of faces away from the base point.
* `BorderedFloer.CodeGluing.IsLoopCode`: what the arcs of a bordered code satisfy.
* `BorderedFloer.CodeGluing.labelCount`: counted polygons with given corners at the extra point.

## Main statements

* `BorderedFloer.CodeGluing.sum_faces_eq`: sums over sets of faces.
* `BorderedFloer.CodeGluing.block_typeDMatrix`: the coefficients of the structure matrix.
-/

namespace BorderedFloer.CodeGluing

open Finset Function HeegaardFloer CurveClassification CurveTwist

variable {m g : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)} {P S : Finset (Fin m × ZMod 4)}

/-- The set of corners is a union of faces away from the base point. -/
def IsFaceUnion (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (P S : Finset (Fin m × ZMod 4)) : Prop :=
  (∀ d, faceNext edge d ∈ S ↔ d ∈ S) ∧ ∀ d ∈ S, d ∉ P

instance (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (P S : Finset (Fin m × ZMod 4)) :
    Decidable (IsFaceUnion edge P S) := by
  unfold IsFaceUnion
  infer_instance

/-- An end lies on an α-curve: at the extra point every end does. -/
def IsAlphaEnd (p₀ : Fin m) (d : Fin m × ZMod 4) : Prop :=
  d.1 = p₀ ∨ d.2 = 0 ∨ d.2 = 2

/-- The α-curve of an end of an α-curve. -/
def alphaLabel (p₀ : Fin m) (low : Fin m → Fin g ⊕ Fin 2) (d : Fin m × ZMod 4) : Fin g ⊕ Fin 2 :=
  if d.1 = p₀ then Sum.inr (if d.2 = 0 ∨ d.2 = 2 then 0 else 1) else low d.1

/-- The arcs and the marked corners behave as those of a nice bordered diagram. -/
structure IsLoopCode (p₀ : Fin m) (edge : Fin m × ZMod 4 → Fin m × ZMod 4)
    (low : Fin m → Fin g ⊕ Fin 2) (P : Finset (Fin m × ZMod 4)) : Prop where
  /-- An arc has two ends. -/
  edge_edge : ∀ d, edge (edge d) = d
  /-- They differ. -/
  edge_ne : ∀ d, edge d ≠ d
  /-- An arc of an α-curve has both ends on α-curves. -/
  isAlphaEnd_edge : ∀ d, IsAlphaEnd p₀ d → IsAlphaEnd p₀ (edge d)
  /-- They are on one curve. -/
  alphaLabel_edge : ∀ d, IsAlphaEnd p₀ d → alphaLabel p₀ low (edge d) = alphaLabel p₀ low d
  /-- The corners of the base point fill whole faces. -/
  faceNext_mem : ∀ d, faceNext edge d ∈ P ↔ d ∈ P
  /-- The corner `0` at the extra point is one of them. -/
  base_mem : (p₀, 0) ∈ P
  /-- The other faces are small. -/
  hasSmallFaces : HasSmallFaces p₀ edge P

/-- Passing to the next corner any number of times stays inside a set closed under it. -/
theorem iterate_mem_iff (hS : ∀ d, faceNext edge d ∈ S ↔ d ∈ S) (n : ℕ) (d : Fin m × ZMod 4) :
    (faceNext edge)^[n] d ∈ S ↔ d ∈ S := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply, ih, hS]

/-- A closed set of corners contains the faces it meets. -/
theorem faceOf_subset (hedge : ∀ d, edge (edge d) = d) (hS : ∀ d, faceNext edge d ∈ S ↔ d ∈ S)
    {d : Fin m × ZMod 4} (hd : d ∈ S) : faceOf edge d ⊆ S := fun e he => by
  obtain ⟨n, rfl⟩ := (mem_faceOf_iff hedge).1 he
  exact (iterate_mem_iff hS n d).2 hd

/-- A union of faces is the union of the faces through its corners. -/
theorem IsFaceUnion.biUnion_image (hedge : ∀ d, edge (edge d) = d) (h : IsFaceUnion edge P S) :
    (S.image (faceOf edge)).biUnion id = S := by
  ext e
  simp only [Finset.mem_biUnion, Finset.mem_image, id_eq]
  constructor
  · rintro ⟨_, ⟨d, hd, rfl⟩, he⟩
    exact faceOf_subset hedge h.1 hd he
  · exact fun he => ⟨_, ⟨e, he, rfl⟩, FloerAnalysis.CodeDarts.mem_faceOf_self hedge e⟩

/-- A set of faces away from the base point is recovered from its union, which is a union of
faces. -/
theorem isFaceUnion_biUnion (hedge : ∀ d, edge (edge d) = d)
    (hP : ∀ d, faceNext edge d ∈ P ↔ d ∈ P) {F : Finset (Finset (Fin m × ZMod 4))}
    (hF : F ⊆ faces edge P) :
    IsFaceUnion edge P (F.biUnion id) ∧ (F.biUnion id).image (faceOf edge) = F := by
  have hmem : ∀ {Φ}, Φ ∈ F → ∃ d, d ∉ P ∧ faceOf edge d = Φ := fun hΦ => by
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 (hF hΦ)
    exact ⟨d, (Finset.mem_filter.1 hd).2, rfl⟩
  have key : ∀ d, d ∈ F.biUnion id → d ∉ P ∧ faceOf edge d ∈ F := fun e he => by
    obtain ⟨Φ, hΦ, hd⟩ := Finset.mem_biUnion.1 he
    obtain ⟨c, hc, rfl⟩ := hmem hΦ
    rw [FloerAnalysis.CodeDarts.faceOf_eq_of_mem hedge hd]
    obtain ⟨n, rfl⟩ := (mem_faceOf_iff hedge).1 (show e ∈ faceOf edge c from hd)
    exact ⟨fun h => hc ((iterate_mem_iff hP n c).1 h), hΦ⟩
  refine ⟨⟨fun d => ?_, fun d hd => (key d hd).1⟩, ?_⟩
  · have e : faceOf edge (faceNext edge d) = faceOf edge d :=
      FloerAnalysis.CodeDarts.faceOf_eq_of_mem hedge ((mem_faceOf_iff hedge).2 ⟨1, rfl⟩)
    constructor <;> intro hd <;> refine Finset.mem_biUnion.2 ⟨_, (key _ hd).2, ?_⟩
    · rw [e]; exact FloerAnalysis.CodeDarts.mem_faceOf_self hedge d
    · rw [← e]; exact FloerAnalysis.CodeDarts.mem_faceOf_self hedge _
  · ext Φ
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 h
      exact (key d hd).2
    · obtain ⟨c, -, rfl⟩ := hmem h
      exact Finset.mem_image.2 ⟨c,
        Finset.mem_biUnion.2 ⟨_, h, FloerAnalysis.CodeDarts.mem_faceOf_self hedge c⟩, rfl⟩

/-- **A sum over the sets of faces away from the base point is a sum over unions of faces.** -/
theorem sum_faces_eq {A : Type*} [AddCommMonoid A] (hedge : ∀ d, edge (edge d) = d)
    (hP : ∀ d, faceNext edge d ∈ P ↔ d ∈ P) (p : Finset (Fin m × ZMod 4) → Prop)
    [DecidablePred p] (f : Finset (Fin m × ZMod 4) → A) :
    ∑ F ∈ (faces edge P).powerset.filter (fun F => p (F.biUnion id)), f (F.biUnion id) =
      ∑ S ∈ Finset.univ.filter (fun S => IsFaceUnion edge P S ∧ p S), f S := by
  refine Finset.sum_bij' (fun F _ => F.biUnion id) (fun S _ => S.image (faceOf edge))
    (fun F hF => ?_) (fun S hS => ?_) (fun F hF => ?_) (fun S hS => ?_) (fun F _ => rfl)
  · rw [Finset.mem_filter, Finset.mem_powerset] at hF
    exact Finset.mem_filter.2
      ⟨Finset.mem_univ _, (isFaceUnion_biUnion hedge hP hF.1).1, hF.2⟩
  · obtain ⟨-, hu, hp⟩ := Finset.mem_filter.1 hS
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun Φ hΦ => ?_, ?_⟩
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hΦ
      exact Finset.mem_image.2 ⟨d, Finset.mem_filter.2 ⟨Finset.mem_univ _, hu.2 d hd⟩, rfl⟩
    · rwa [hu.biUnion_image hedge]
  · rw [Finset.mem_filter, Finset.mem_powerset] at hF
    exact (isFaceUnion_biUnion hedge hP hF.1).2
  · exact (Finset.mem_filter.1 hS).2.1.biUnion_image hedge

/-! ### Connected sets of corners -/

/-- Two corners are a step apart in the search for the corners of a disc. -/
def IsStep (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (d e : Fin m × ZMod 4) : Prop :=
  d = (e.1, e.2 + 1) ∨ d = (e.1, e.2 - 1) ∨ faceNext edge d = e

/-- The search reaches all of `S` from `d` exactly when a property of `d` which passes along
steps inside `S` holds on all of `S`. -/
theorem iterate_grow_eq_iff_forall {d : Fin m × ZMod 4} (hd : d ∈ S) :
    (grow edge S)^[S.card] {d} = S ↔ ∀ Q : Fin m × ZMod 4 → Prop, Q d →
      (∀ a ∈ S, ∀ b ∈ S, IsStep edge a b → Q a → Q b) → ∀ a ∈ S, Q a := by
  classical
  rw [iterate_grow_eq_iff hd]
  constructor
  · intro h Q hQ hstep a ha
    have hT := h (S.filter Q) (Finset.filter_subset _ _) (Finset.mem_filter.2 ⟨hd, hQ⟩)
      fun b hb => by
        obtain ⟨hbS, hb⟩ := Finset.mem_filter.1 hb
        refine Finset.mem_filter.2 ⟨hbS, ?_⟩
        rcases hb with hb | hb | hb | ⟨e, he, rfl⟩
        · exact (Finset.mem_filter.1 hb).2
        · exact hstep _ (Finset.mem_filter.1 hb).1 _ hbS (Or.inl rfl) (Finset.mem_filter.1 hb).2
        · exact hstep _ (Finset.mem_filter.1 hb).1 _ hbS (Or.inr (Or.inl rfl))
            (Finset.mem_filter.1 hb).2
        · exact hstep _ (Finset.mem_filter.1 he).1 _ hbS (Or.inr (Or.inr rfl))
            (Finset.mem_filter.1 he).2
    rw [← hT] at ha
    exact (Finset.mem_filter.1 ha).2
  · intro h T hTS hdT hT
    refine Finset.Subset.antisymm hTS fun a ha => h (· ∈ T) hdT (fun b _ c hc hbc hb => ?_) a ha
    refine hT (Finset.mem_filter.2 ⟨hc, ?_⟩)
    rcases hbc with e | e | e
    · exact Or.inr (Or.inl (e ▸ hb))
    · exact Or.inr (Or.inr (Or.inl (e ▸ hb)))
    · exact Or.inr (Or.inr (Or.inr ⟨b, hb, e⟩))

/-! ### The coefficients of the structure matrix -/

/-- The labels of the corners of `S` at the extra point. -/
def pointLabels (p₀ : Fin m) (S : Finset (Fin m × ZMod 4)) : Finset (ZMod 4) :=
  Finset.univ.filter fun j => (p₀, j) ∈ S

/-- The number modulo two of the counted polygons from `x` to `y` with corners `J` at the extra
point. -/
def labelCount (p₀ : Fin m) (edge : Fin m × ZMod 4 → Fin m × ZMod 4)
    (P : Finset (Fin m × ZMod 4)) (J : Finset (ZMod 4)) (x y : Finset (Fin m)) : ZMod 2 :=
  ((Finset.univ.filter fun S =>
    IsFaceUnion edge P S ∧ IsCountedPolygon p₀ edge S x y ∧ pointLabels p₀ S = J).card : ℕ)

/-- The coefficient of the structure matrix between two sides is a combination of the counts. -/
theorem block_typeDMatrix (hedge : ∀ d, edge (edge d) = d)
    (hP : ∀ d, faceNext edge d ∈ P ↔ d ∈ P) (k l : Fin 4)
    (x y : {x : Finset (Fin m) // IsBorderedGenerator p₀ low up x}) :
    block (typeDMatrix p₀ edge low up P) k l x y =
      if sideIdem k = generatorIdem low x.1 ∧ sideIdem l = generatorIdem low y.1 then
        ∑ J, (TorusAlgebra.ρ J).1 k l * labelCount p₀ edge P J x.1 y.1
      else 0 := by
  have hone : (1 : TorusAlgebra) = TorusAlgebra.ρ ∅ :=
    TorusAlgebra.ext rfl rfl rfl rfl rfl rfl rfl rfl
  have hsum : (∑ F ∈ (faces edge P).powerset.filter
        (fun F => IsCountedPolygon p₀ edge (F.biUnion id) x.1 y.1),
      if cornerCount (F.biUnion id) p₀ = 0 then 1
      else TorusAlgebra.ρ (Finset.univ.filter fun j => (p₀, j) ∈ F.biUnion id)) =
      ∑ S ∈ Finset.univ.filter
        (fun S => IsFaceUnion edge P S ∧ IsCountedPolygon p₀ edge S x.1 y.1),
        TorusAlgebra.ρ (pointLabels p₀ S) := by
    rw [sum_faces_eq hedge hP (fun S => IsCountedPolygon p₀ edge S x.1 y.1)
      fun S => if cornerCount S p₀ = 0 then 1
        else TorusAlgebra.ρ (Finset.univ.filter fun j => (p₀, j) ∈ S)]
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs with h
    · rw [hone]
      exact congrArg _ (Finset.card_eq_zero.1 h).symm
    · rfl
  rw [block, Matrix.map_apply, typeDMatrix, hsum, coe_ι_mul_mul_ι_apply]
  refine if_congr Iff.rfl ?_ rfl
  rw [AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply,
    ← Finset.sum_fiberwise (g := pointLabels p₀)]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [labelCount, ← nsmul_eq_mul', ← Finset.sum_const]
  refine Finset.sum_congr ?_ fun S hS => ?_
  · ext S
    simp [and_assoc]
  · rw [(Finset.mem_filter.1 hS).2.2.2]

end BorderedFloer.CodeGluing
