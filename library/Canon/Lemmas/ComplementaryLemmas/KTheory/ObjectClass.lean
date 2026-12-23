/-
The class of an object of a permutative category in the homotopy of its K-theory spectrum.
-/
import Canon.Lemmas.ComplementaryLemmas.KTheory.AdditiveCocycle
import Canon.Lemmas.ComplementaryLemmas.KTheory.Groups
import Canon.Lemmas.ComplementaryLemmas.KTheory.TwoTriangles

/-!
# The class of an object in K-theory

A vertex of the level zero of a symmetric spectrum gives a square in the second level with constant
boundary, by applying the structure maps twice.  For the K-theory spectrum of a permutative category
an object gives such a vertex; an additive function that does not vanish on the object shows that
its class is not trivial.

## Main results

All names are in `ComplementaryLemmas.ObjectClass`.

* `diagram P z`: the sum diagram with one value `P`.
* `isPair x`: the square of a vertex `x` of the level zero of a spectrum.
* `objectClass P`: the class of an object.
* `levelGroupMap_objectClass_ne_one`: the criterion with additive functions.
-/

open CategoryTheory MonoidalCategory PermutativeCategory Simplicial Opposite

noncomputable section

namespace ComplementaryLemmas.ObjectClass

section Diagram

variable {C : Type} [SmallCategory C] [MonoidalCategory C]

open Classical in
/-- The object `P` or the unit. -/
def pick (P : C) (p : Prop) : C := if p then P else 𝟙_ C

/-- If the condition holds, the object is picked. -/
theorem pick_pos (P : C) {p : Prop} (h : p) : pick P p = P := if_pos h

/-- If the condition fails, the unit is picked. -/
theorem pick_neg (P : C) {p : Prop} (h : ¬ p) : pick P p = 𝟙_ C := if_neg h

variable [SymmetricCategory C] [PermutativeCategory C]

/-- The sum of the objects picked for two disjoint sets. -/
theorem pick_tensor (P : C) {B : FinBasedSet} (z : B.obj.X) {S T : Index B}
    (h : Disjoint S.1 T.1) : pick P (z ∈ S.1) ⊗ pick P (z ∈ T.1) = pick P (z ∈ (S.union T).1) := by
  by_cases hp : z ∈ S.1
  · rw [pick_pos P hp, pick_neg P fun hq => Set.disjoint_left.1 h hp hq,
      pick_pos P (show z ∈ (S.union T).1 from .inl hp), PermutativeCategory.tensor_unit]
  · by_cases hq : z ∈ T.1
    · rw [pick_neg P hp, pick_pos P hq, pick_pos P (show z ∈ (S.union T).1 from .inr hq),
        PermutativeCategory.unit_tensor]
    · rw [pick_neg P hp, pick_neg P hq,
        pick_neg P (show ¬ z ∈ (S.union T).1 from not_or.2 ⟨hp, hq⟩),
        PermutativeCategory.unit_tensor]

/-- The symmetry of two objects one of which is the unit. -/
theorem braiding_eq_eqToHom {X Y : C} (h : X = 𝟙_ C ∨ Y = 𝟙_ C) (e : X ⊗ Y = Y ⊗ X) :
    (β_ X Y).hom = eqToHom e := by
  rcases h with rfl | rfl
  · rw [← cancel_mono (ρ_ Y).hom, braiding_rightUnitor, PermutativeCategory.leftUnitor_hom,
      PermutativeCategory.rightUnitor_hom, eqToHom_trans]
  · rw [← cancel_mono (λ_ X).hom, braiding_leftUnitor, PermutativeCategory.leftUnitor_hom,
      PermutativeCategory.rightUnitor_hom, eqToHom_trans]

/-- The sum diagram with the value `P` at one point and the unit elsewhere. -/
def diagram (P : C) {B : FinBasedSet} (z : B.obj.X) : SumDiagram C B where
  X S := pick P (z ∈ S.1)
  ρ S T h := eqToIso (pick_tensor P z h)
  X_empty := pick_neg P (Set.notMem_empty z)
  ρ_empty S h := by
    simp only [PermutativeCategory.rightUnitor_hom, whiskerLeft_eqToHom, eqToHom_trans,
      eqToIso.hom]
  ρ_comm S T h := by
    have h' : pick P (z ∈ S.1) = 𝟙_ C ∨ pick P (z ∈ T.1) = 𝟙_ C := by
      by_cases hz : z ∈ S.1
      · exact .inr (pick_neg P fun hz' => Set.disjoint_left.1 h hz hz')
      · exact .inl (pick_neg P hz)
    rw [braiding_eq_eqToHom h' ((pick_tensor P z h).trans
      ((congrArg (pick P) (propext or_comm)).trans (pick_tensor P z h.symm).symm))]
    simp only [eqToHom_trans, eqToIso.hom]
  ρ_assoc S T U h₁ h₂ h₃ h₄ := by
    simp only [PermutativeCategory.associator_hom, whiskerLeft_eqToHom, eqToHom_whiskerRight,
      eqToHom_trans, eqToIso.hom]

end Diagram

section Spectrum

open SSet TwoTriangles RingKTheory

variable (E : SSet.SymmetricSpectrum.{0})

/-- The base vertex of a level of a spectrum. -/
def baseVertex (n : ℕ) : (E.X n) _⦋0⦌ := (E.base n).app _ PUnit.unit

/-- The point of the base vertex is the base point. -/
theorem realizationPoint_baseVertex (n : ℕ) :
    realizationPoint (baseVertex E n) = levelPoint E n := by
  have h : SSet.yonedaEquiv.symm (baseVertex E n) =
      CartesianMonoidalCategory.toUnit (SSet.stdSimplex.obj (.mk 0)) ≫ E.base n :=
    SSet.yonedaEquiv.symm_apply_eq.2 rfl
  rw [realizationPoint, h, levelPoint]

/-- The simplices constant at the base vertex. -/
theorem constSimplex_baseVertex (n k : ℕ) :
    constSimplex (baseVertex E n) k = (E.base n).app (op ⦋k⦌) PUnit.unit :=
  (NatTrans.naturality_apply (E.base n) (SimplexCategory.const ⦋k⦌ ⦋0⦌ 0).op PUnit.unit).symm

variable {E} {k : ℕ}

/-- The simplex of the second level given by a simplex of the level zero and two simplices of the
interval. -/
def square (x : (E.X 0) _⦋k⦌) (t u : (Δ[1] : SSet.{0}) _⦋k⦌) : (E.X 2) _⦋k⦌ :=
  (E.σ 1).app _ ((E.σ 0).app _ (x, t), u)

/-- Simplicial maps act on the three parts. -/
theorem map_square {k' : ℕ} (θ : ⦋k'⦌ ⟶ ⦋k⦌) (x : (E.X 0) _⦋k⦌) (t u : (Δ[1] : SSet.{0}) _⦋k⦌) :
    (E.X 2).map θ.op (square x t u) = square ((E.X 0).map θ.op x) ((Δ[1] : SSet.{0}).map θ.op t)
      ((Δ[1] : SSet.{0}).map θ.op u) := by
  let y : (E.X 0 ⊗ Δ[1] : SSet.{0}).obj (op ⦋k⦌) := (x, t)
  let z : (E.X 1 ⊗ Δ[1] : SSet.{0}).obj (op ⦋k⦌) := ((E.σ 0).app _ y, u)
  have h0 : (E.σ 0).app (op ⦋k'⦌) ((E.X 0).map θ.op x, (Δ[1] : SSet.{0}).map θ.op t) =
      (E.X 1).map θ.op ((E.σ 0).app _ y) := NatTrans.naturality_apply (E.σ 0) θ.op y
  rw [square, square, h0]
  exact (NatTrans.naturality_apply (E.σ 1) θ.op z).symm

/-- The simplex is constant if the second simplex of the interval is on the boundary. -/
theorem square_eq_of_right (x : (E.X 0) _⦋k⦌) (t : (Δ[1] : SSet.{0}) _⦋k⦌)
    {u : (Δ[1] : SSet.{0}) _⦋k⦌} (hu : u ∈ (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj _) :
    square x t u = constSimplex (baseVertex E 2) k := by
  rw [constSimplex_baseVertex]
  exact congrArg (fun f => f.app (op ⦋k⦌) ((E.σ 0).app _ (x, t), ⟨u, hu⟩)) (E.σ_boundary 1)

/-- The simplex is constant if the first simplex of the interval is on the boundary. -/
theorem square_eq_of_left (x : (E.X 0) _⦋k⦌) {t : (Δ[1] : SSet.{0}) _⦋k⦌}
    (ht : t ∈ (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj _) (u : (Δ[1] : SSet.{0}) _⦋k⦌) :
    square x t u = constSimplex (baseVertex E 2) k := by
  rw [constSimplex_baseVertex]
  have h : (E.σ 0).app (op ⦋k⦌) (x, t) = (E.base 1).app (op ⦋k⦌) PUnit.unit :=
    congrArg (fun f => f.app (op ⦋k⦌) (x, ⟨t, ht⟩)) (E.σ_boundary 0)
  refine (congrArg (fun y => (E.σ 1).app (op ⦋k⦌) (y, u)) h).trans ?_
  exact congrArg (fun f => f.app (op ⦋k⦌) (PUnit.unit, u)) (E.σ_base 1)

/-- The triangle of the interval with the vertices 0, 1, 1. -/
def early : (Δ[1] : SSet.{0}) _⦋2⦌ := stdSimplex.objEquiv.symm (SimplexCategory.σ 1)

/-- The triangle of the interval with the vertices 0, 0, 1. -/
def late : (Δ[1] : SSet.{0}) _⦋2⦌ := stdSimplex.objEquiv.symm (SimplexCategory.σ 0)

/-- A constant simplex of the interval is on the boundary. -/
theorem mem_boundary {t : (Δ[1] : SSet.{0}) _⦋k⦌} {a b : Fin 2} (h : ∀ i, t i = a) (hab : a ≠ b) :
    t ∈ (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj (op ⦋k⦌) :=
  fun hs => (hs b).elim fun i hi => hab ((h i).symm.trans hi)

/-- **The pair of triangles of a vertex of the level zero**. -/
theorem isPair (x : (E.X 0) _⦋0⦌) : IsPair (levelPoint E 2)
    (square (constSimplex x 2) early late) (square (constSimplex x 2) late early) := by
  have h0 : ∀ i, ((Δ[1] : SSet.{0}).δ 0 early) i = 1 := by decide
  have h2 : ∀ i, ((Δ[1] : SSet.{0}).δ 2 late) i = 0 := by decide
  have h1 : (Δ[1] : SSet.{0}).δ 1 early = (Δ[1] : SSet.{0}).δ 1 late :=
    SSet.stdSimplex.ext _ _ (by decide)
  have key (i : Fin 3) (t u : (Δ[1] : SSet.{0}) _⦋2⦌) :
      (E.X 2).δ i (square (constSimplex x 2) t u) = square (constSimplex x 1)
        ((Δ[1] : SSet.{0}).δ i t) ((Δ[1] : SSet.{0}).δ i u) :=
    (map_square (SimplexCategory.δ i) _ t u).trans (by rw [map_constSimplex]; rfl)
  rw [← realizationPoint_baseVertex]
  refine IsPair.of_faces ?_ ?_ ?_ ?_ ?_
  · rw [key, square_eq_of_left _ (mem_boundary h0 (b := 0) (by decide))]
  · rw [key, square_eq_of_right _ _ (mem_boundary h2 (b := 1) (by decide))]
  · rw [key, square_eq_of_right _ _ (mem_boundary h0 (b := 0) (by decide))]
  · rw [key, square_eq_of_left _ (mem_boundary h2 (b := 1) (by decide))]
  · rw [key, key, h1]

end Spectrum

section Class

open SSet SSet.SymmetricSpectrum TwoTriangles RingKTheory AdditiveCocycle

variable {C : Type} [SmallCategory C] [MonoidalCategory C] [SymmetricCategory C]
  [PermutativeCategory C]

/-- The vertex of an object in the level zero of the K-theory spectrum. -/
def vertex (P : C) : ((kTheory C).X 0) _⦋0⦌ :=
  ComposableArrows.mk₀ (diagram P (B := (sphereFinBased 0).obj (op ⦋0⦌))
    (some ⟨Fin.elim0, fun i => i.elim0⟩))

/-- The point of the sphere of dimension two given by two simplices of the interval. -/
theorem sphereLevelσ_sphereLevelσ {s u : (Δ[1] : SSet.{0}) _⦋2⦌} (h : ∀ i : Fin 2,
    CubeInterior (op ⦋2⦌) ((![s, u] : Fin 2 → (Δ[1] : SSet.{0}) _⦋2⦌) i))
    (v : OpenCube.{0} 0 (op ⦋2⦌)) :
    (sphereLevelσ.{0} 1).app _ ((sphereLevelσ.{0} 0).app _ (some v, s), u) =
      some ⟨![s, u], h⟩ := by
  have h1 : (sphereLevelσ.{0} 0).app (op ⦋2⦌) (some v, s) = some ⟨fun _ => s, fun _ => h 0⟩ := by
    refine (congrArg OpenCube.normalize (funext fun i => ?_)).trans (dif_pos fun _ => h 0)
    fin_cases i
    rfl
  rw [h1]
  refine (congrArg OpenCube.normalize (funext fun i => ?_)).trans (dif_pos h)
  fin_cases i <;> rfl

/-- The cochain of an additive function at the triangles of an object. -/
theorem cochain_square {A : Type} [AddCommGroup A] (t : C → A) (P : C)
    {s u : (Δ[1] : SSet.{0}) _⦋2⦌} (h : ∀ i : Fin 2,
      CubeInterior (op ⦋2⦌) ((![s, u] : Fin 2 → (Δ[1] : SSet.{0}) _⦋2⦌) i)) :
    cochain t (square (constSimplex (vertex P) 2) s u) = t (pick P (s 0 ≠ s 1 ∧ u 1 ≠ u 2)) := by
  change t (pick P ((sphereLevelσ.{0} 1).app _ ((sphereLevelσ.{0} 0).app _
    ((sphereLevel.{0} 0).map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op
      (some ⟨Fin.elim0, fun i => i.elim0⟩), s), u) ∈ (steps (0 : Fin 3) 1 1 2).1)) = _
  have h0 : (sphereLevel.{0} 0).map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op
      (some ⟨Fin.elim0, fun i => i.elim0⟩) =
        some (⟨fun i => i.elim0, fun i => i.elim0⟩ : OpenCube.{0} 0 (op ⦋2⦌)) :=
    (congrArg OpenCube.normalize (funext fun i => i.elim0)).trans (dif_pos fun i => i.elim0)
  rw [h0, sphereLevelσ_sphereLevelσ h]
  refine congrArg (fun p => t (pick P p)) (propext ⟨?_, fun h' => ⟨_, rfl, h'⟩⟩)
  rintro ⟨v, hv, h'⟩
  obtain rfl := Option.some.inj hv
  exact h'

/-- **The class of an object** in the second homotopy group of the second level of the K-theory
spectrum. -/
def objectClass (P : C) : LevelGroup (kTheory C) 2 0 :=
  loopClass (isPair (vertex P))

/-- The two triangles of the interval used are not on the boundary. -/
theorem cubeInterior_early_late (i : Fin 2) :
    CubeInterior (op ⦋2⦌) ((![early, late] : Fin 2 → (Δ[1] : SSet.{0}) _⦋2⦌) i) ∧
      CubeInterior (op ⦋2⦌) ((![late, early] : Fin 2 → (Δ[1] : SSet.{0}) _⦋2⦌) i) := by
  have h (t : (Δ[1] : SSet.{0}) _⦋2⦌) (h : t 0 ≠ t 2) : CubeInterior (op ⦋2⦌) t :=
    cubeInterior_of_ne h
  fin_cases i
  · exact ⟨h early (by decide), h late (by decide)⟩
  · exact ⟨h late (by decide), h early (by decide)⟩

variable {D : Type} [SmallCategory D] [MonoidalCategory D] [SymmetricCategory D]
  [PermutativeCategory D] {F : C ⥤ D} (hF : StrictKTheory.IsStrict F)
  {A : Type} [AddCommGroup A] {t : D → A}

/-- **An additive function that does not vanish on the image of an object shows that the image of
its class is not trivial**. -/
theorem levelGroupMap_objectClass_ne_one (ht : IsAdditive t) {P : C} (h : t (F.obj P) ≠ 0) :
    levelGroupMap (StrictKTheory.spectrumMap hF) 2 1 (objectClass P) ≠ 1 := by
  let f : kTheory C ⟶ kTheory D := StrictKTheory.spectrumMap hF
  have h' : IsPair (levelPoint (kTheory D) 2)
      ((Hom.app f 2).app _ (square (constSimplex (vertex P) 2) early late))
      ((Hom.app f 2).app _ (square (constSimplex (vertex P) 2) late early)) :=
    levelMap_levelPoint f 2 ▸ (isPair (vertex P)).map (Hom.app f 2)
  refine (piMap_loopClass (isPair (vertex P)) (Hom.app f 2) (levelMap_levelPoint f 2)
    h').trans_ne ?_
  refine loopClass_ne_one (κ := cochain t) (coboundary_cochain ht) h' (cochain_map_eq_zero ht) ?_ ?_
  · change cochain (fun X => t (F.obj X)) (square (constSimplex (vertex P) 2) late early) = 0
    rw [cochain_square _ P fun i => (cubeInterior_early_late i).2, pick_neg P (by decide), hF.unit,
      ht.unit]
  · change cochain (fun X => t (F.obj X)) (square (constSimplex (vertex P) 2) early late) ≠ 0
    rw [cochain_square _ P fun i => (cubeInterior_early_late i).1, pick_pos P (by decide)]
    exact h

end Class

end ComplementaryLemmas.ObjectClass
