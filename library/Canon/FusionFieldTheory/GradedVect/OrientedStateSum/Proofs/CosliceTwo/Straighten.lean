import Canon.FusionFieldTheory.Proofs.RotationSphere.MiddleWitnesses
import Canon.Lemmas.HigherCat.ClosedCells
import Canon.Lemmas.HigherCat.ContractibleBase
import Canon.Lemmas.HigherCat.HoPullbackOfIso
import Canon.Lemmas.HigherCat.UnderlyingSegalTwoComplete
import Canon.Lemmas.HigherCat.VertexPowerSegal

/-!
# Straightening triangles with vertices in the source

In a Segal space whose objects are weakly contractible, the other two edges of a triangle with
one degenerate outer edge are homotopic, as maps out of any space of triangles. For a map
`u : U ⟶ X` of multi-simplicial spaces with weakly contractible source this applies to the lines
of `X` with vertices in `U`, so it compares arrows with both ends in `U`. Under a further looping
the same comparison is made by two maps of squares with a common section.

## Main results

* `FusionFieldTheory.mk_δ_one_eq_of_δ_zero_degenerate`, `mk_δ_one_eq_of_δ_two_degenerate`.
* `FusionFieldTheory.relLine`, `relLineEdge`: lines with vertices in the source.
* `FusionFieldTheory.mk_relLoopingMap_eq_of_section`: two retractions loop to homotopic maps.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace FusionFieldTheory

open HigherCat HigherCat.NUpleSimplicialSpace

/-! ### Triangles over a contractible space of objects -/

section Triangle

/-- Maps into a weakly contractible Kan complex are homotopic. -/
theorem mk_eq_of_isWeakEquivalence_toUnit {T K : SSet.{u}} [SSet.KanComplex K]
    (hK : IsWeakEquivalence (toUnit K)) (f g : T ⟶ K) :
    HomotopyClass.mk f = HomotopyClass.mk g := by
  have : SSet.KanComplex (𝟙_ SSet.{u}) := kanComplex_of_isTerminal isTerminalTensorUnit
  obtain ⟨t, ht, -⟩ := hK.exists_homotopyInverse
  have hf := HomotopyClass.mk_comp_congr_right f ht
  have hg := HomotopyClass.mk_comp_congr_right g ht
  rw [Category.comp_id, ← Category.assoc] at hf hg
  rw [← hf, ← hg, toUnit_unique (f ≫ toUnit K) (g ≫ toUnit K)]

/-- In a Segal space with weakly contractible objects a triangle is its two short edges. -/
theorem isWeakEquivalence_lift_δ {P : SimplicialObject SSet.{u}} (hP : IsSegalSpace P)
    (c₀ : IsWeakEquivalence (toUnit (P _⦋0⦌))) :
    IsWeakEquivalence (lift (P.δ (2 : Fin 3)) (P.δ (0 : Fin 3))) := by
  have := hP.1 0
  have := hP.1 1
  have e₂ : SimplexCategory.subinterval (n := 1 + 1) 0 1 (by omega) = SimplexCategory.δ 2 := by
    ext i : 3
    fin_cases i <;> rfl
  have e₀ : SimplexCategory.subinterval (n := 1 + 1) 1 1 le_rfl = SimplexCategory.δ 0 := by
    ext i : 3
    fin_cases i <;> rfl
  have h := isWeakEquivalence_lift_of_isHomotopyPullback_of_isWeakEquivalence_toUnit c₀ (hP.2 1 1)
  rw [e₂, e₀] at h
  exact h

/-- Triangles with homotopic short edges have homotopic long edges. -/
theorem mk_δ_one_congr {P : SimplicialObject SSet.{u}} (hP : IsSegalSpace P)
    (c₀ : IsWeakEquivalence (toUnit (P _⦋0⦌))) {T : SSet.{u}} {g g' : T ⟶ P _⦋2⦌}
    (h₂ : HomotopyClass.mk (g ≫ P.δ 2) = HomotopyClass.mk (g' ≫ P.δ 2))
    (h₀ : HomotopyClass.mk (g ≫ P.δ 0) = HomotopyClass.mk (g' ≫ P.δ 0)) :
    HomotopyClass.mk (g ≫ P.δ (1 : Fin 3)) = HomotopyClass.mk (g' ≫ P.δ 1) := by
  have := hP.1 1
  have := hP.1 2
  have := kanComplex_tensor (P _⦋1⦌) (P _⦋1⦌)
  obtain ⟨t, ht, -⟩ := (isWeakEquivalence_lift_δ hP c₀).exists_homotopyInverse
  have h := HomotopyClass.mk_comp_congr_left (RotationSphere.mk_lift_congr h₂ h₀) t
  have hg := HomotopyClass.mk_comp_congr_right g ht
  have hg' := HomotopyClass.mk_comp_congr_right g' ht
  rw [← comp_lift, ← comp_lift, Category.assoc, Category.assoc] at h
  rw [Category.comp_id] at hg hg'
  exact HomotopyClass.mk_comp_congr_left (hg.symm.trans (h.trans hg')) _

/-- **A triangle with degenerate last edge**: its other two edges are homotopic. -/
theorem mk_δ_one_eq_of_δ_zero_degenerate {P : SimplicialObject SSet.{u}} (hP : IsSegalSpace P)
    (c₀ : IsWeakEquivalence (toUnit (P _⦋0⦌))) {T : SSet.{u}} (g : T ⟶ P _⦋2⦌)
    (h : T ⟶ P _⦋0⦌) (hd : HomotopyClass.mk (g ≫ P.δ 0) = HomotopyClass.mk (h ≫ P.σ 0)) :
    HomotopyClass.mk (g ≫ P.δ (1 : Fin 3)) = HomotopyClass.mk (g ≫ P.δ 2) := by
  have := hP.1 0
  have e₂ : P.σ (1 : Fin 2) ≫ P.δ (2 : Fin 3) = 𝟙 _ := P.δ_comp_σ_succ (i := (1 : Fin 2))
  have e₁ : P.σ (1 : Fin 2) ≫ P.δ (1 : Fin 3) = 𝟙 _ := P.δ_comp_σ_self' (j := (1 : Fin 3)) rfl
  have e₀ : P.σ (1 : Fin 2) ≫ P.δ (0 : Fin 3) = P.δ (0 : Fin 2) ≫ P.σ 0 :=
    P.δ_comp_σ_of_le (i := (0 : Fin 2)) (j := (0 : Fin 1)) (Fin.zero_le _)
  refine (mk_δ_one_congr hP c₀ (g' := (g ≫ P.δ 2) ≫ P.σ 1) ?_ ?_).trans ?_
  · rw [Category.assoc, e₂, Category.comp_id]
  · rw [Category.assoc (g ≫ P.δ 2), e₀, ← Category.assoc]
    exact hd.trans
      (HomotopyClass.mk_comp_congr_left (mk_eq_of_isWeakEquivalence_toUnit c₀ h _) _)
  · rw [Category.assoc (g ≫ P.δ 2), e₁, Category.comp_id]

/-- **A triangle with degenerate first edge**: its other two edges are homotopic. -/
theorem mk_δ_one_eq_of_δ_two_degenerate {P : SimplicialObject SSet.{u}} (hP : IsSegalSpace P)
    (c₀ : IsWeakEquivalence (toUnit (P _⦋0⦌))) {T : SSet.{u}} (g : T ⟶ P _⦋2⦌)
    (h : T ⟶ P _⦋0⦌) (hd : HomotopyClass.mk (g ≫ P.δ 2) = HomotopyClass.mk (h ≫ P.σ 0)) :
    HomotopyClass.mk (g ≫ P.δ (1 : Fin 3)) = HomotopyClass.mk (g ≫ P.δ 0) := by
  have := hP.1 0
  have e₁ : P.σ (0 : Fin 2) ≫ P.δ (1 : Fin 3) = 𝟙 _ := P.δ_comp_σ_succ (i := (0 : Fin 2))
  have e₀ : P.σ (0 : Fin 2) ≫ P.δ (0 : Fin 3) = 𝟙 _ := P.δ_comp_σ_self (i := (0 : Fin 2))
  have e₂ : P.σ (0 : Fin 2) ≫ P.δ (2 : Fin 3) = P.δ (1 : Fin 2) ≫ P.σ 0 :=
    P.δ_comp_σ_of_gt (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide)
  refine (mk_δ_one_congr hP c₀ (g' := (g ≫ P.δ 0) ≫ P.σ 0) ?_ ?_).trans ?_
  · rw [Category.assoc (g ≫ P.δ 0), e₂, ← Category.assoc]
    exact hd.trans
      (HomotopyClass.mk_comp_congr_left (mk_eq_of_isWeakEquivalence_toUnit c₀ h _) _)
  · rw [Category.assoc, e₀, Category.comp_id]
  · rw [Category.assoc (g ≫ P.δ 0), e₁, Category.comp_id]

end Triangle

/-! ### Lines with vertices in the source -/

section Line

variable {m : ℕ} {U X : NUpleSimplicialSpace.{u} (m + 1)}

/-- The vertices of the chains of a line in the first direction. -/
def lineVertices (X : NUpleSimplicialSpace.{u} (m + 1)) (L : (Fin m → SimplexCategory)ᵒᵖ) :
    X.curry ⋙ (evaluation _ _).obj L ⟶ vertexPower.flip.obj ((X.curry _⦋0⦌).obj L) :=
  Functor.whiskerRight ((vertexMaps m).app X.curry) ((evaluation _ _).obj L)

/-- The line in the first direction at `L`, with the vertices of its chains in the source. -/
def relLine (u : U ⟶ X) (L : (Fin m → SimplexCategory)ᵒᵖ) : SimplicialObject SSet.{u} :=
  hoPullbackFunctor (lineVertices X L)
    (vertexPower.flip.map (((curryMap u).app (op ⦋0⦌)).app L))

/-- The line with vertices in the source is a Segal space when the line is one. -/
theorem isSegalSpace_relLine (u : U ⟶ X) (L : (Fin m → SimplexCategory)ᵒᵖ)
    (kU : ∀ M, SSet.KanComplex (U.obj M)) (kX : ∀ M, SSet.KanComplex (X.obj M))
    (sX : IsSegalSpace (X.curry ⋙ (evaluation _ _).obj L)) : IsSegalSpace (relLine u L) :=
  have : SSet.KanComplex ((X.curry _⦋0⦌).obj L) := kX _
  have : SSet.KanComplex ((U.curry _⦋0⦌).obj L) := kU _
  isSegalSpace_hoPullbackFunctor _ _ sX (isSegalSpace_vertexPower_flip_obj _)
    (isSegalSpace_vertexPower_flip_obj _)

/-- The objects of the line with vertices in a weakly contractible source are weakly
contractible. -/
theorem isWeakEquivalence_toUnit_relLine (u : U ⟶ X) (L : (Fin m → SimplexCategory)ᵒᵖ)
    (kU : ∀ M, SSet.KanComplex (U.obj M)) (kX : ∀ M, SSet.KanComplex (X.obj M))
    (cU : ∀ M, IsWeakEquivalence (toUnit (U.obj M))) :
    IsWeakEquivalence (toUnit ((relLine u L) _⦋0⦌)) := by
  have : SSet.KanComplex ((X.curry _⦋0⦌).obj L) := kX _
  have : SSet.KanComplex ((U.curry _⦋0⦌).obj L) := kU _
  have : SSet.KanComplex ((vertexPower.flip.obj ((X.curry _⦋0⦌).obj L)).obj (op ⦋0⦌)) :=
    kanComplex_vertexPower _ _
  have : SSet.KanComplex ((vertexPower.flip.obj ((U.curry _⦋0⦌).obj L)).obj (op ⦋0⦌)) :=
    kanComplex_vertexPower _ _
  have : SSet.KanComplex ((X.curry ⋙ (evaluation _ _).obj L).obj (op ⦋0⦌)) := kX _
  have hi : (lineVertices X L).app (op ⦋0⦌) = (vertexPowerZeroIso _).inv := by
    refine vertexPower.hom_ext fun v => ?_
    obtain rfl : v = 0 := Subsingleton.elim (α := Fin 1) _ _
    show (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op).app L = 𝟙 _
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ from Subsingleton.elim _ _]
    simp
  have : IsIso ((lineVertices X L).app (op ⦋0⦌)) := hi ▸ inferInstance
  have h : IsWeakEquivalence (toUnit ((vertexPower.flip.obj ((U.curry _⦋0⦌).obj L)).obj
      (op ⦋0⦌))) :=
    (isWeakEquivalence_toUnit_iff
      (isWeakEquivalence_of_isIso (vertexPowerZeroIso ((U.curry _⦋0⦌).obj L)).hom)).2 (cU _)
  have hs := isWeakEquivalence_hoPullback_snd_of_isIso ((lineVertices X L).app (op ⦋0⦌))
    ((vertexPower.flip.map (((curryMap u).app (op ⦋0⦌)).app L)).app (op ⦋0⦌))
  exact (isWeakEquivalence_toUnit_iff hs).2 h

/-- The arrow with both ends in the source of an edge of the line with vertices there. -/
def relLineEdge (u : U ⟶ X) (L : (Fin m → SimplexCategory)ᵒᵖ) :
    (relLine u L) _⦋1⦌ ⟶ (relHom u).obj L :=
  hoPullback.map (𝟙 _) (lift (vertexPower.π _ _ 0) (vertexPower.π _ _ 1))
    (lift (vertexPower.π _ _ 0) (vertexPower.π _ _ 1)) (by rfl) (by rfl)

/-- In the arrows with both ends in a weakly contractible source, the other two edges of a
triangle with vertices there and degenerate last edge are homotopic. -/
theorem mk_relLineEdge_eq (u : U ⟶ X) (L : (Fin m → SimplexCategory)ᵒᵖ)
    (kU : ∀ M, SSet.KanComplex (U.obj M)) (kX : ∀ M, SSet.KanComplex (X.obj M))
    (cU : ∀ M, IsWeakEquivalence (toUnit (U.obj M)))
    (sX : IsSegalSpace (X.curry ⋙ (evaluation _ _).obj L)) {T : SSet.{u}}
    (g : T ⟶ (relLine u L) _⦋2⦌) (h : T ⟶ (relLine u L) _⦋0⦌)
    (hd : HomotopyClass.mk (g ≫ (relLine u L).δ 0) = HomotopyClass.mk (h ≫ (relLine u L).σ 0)) :
    HomotopyClass.mk (g ≫ (relLine u L).δ (1 : Fin 3) ≫ relLineEdge u L) =
      HomotopyClass.mk (g ≫ (relLine u L).δ 2 ≫ relLineEdge u L) := by
  rw [← Category.assoc, ← Category.assoc]
  exact HomotopyClass.mk_comp_congr_left (mk_δ_one_eq_of_δ_zero_degenerate
    (isSegalSpace_relLine u L kU kX sX) (isWeakEquivalence_toUnit_relLine u L kU kX cU) g h hd) _

end Line

/-! ### Retractions under a looping -/

/-- Two maps of squares with a common section by levelwise weak homotopy equivalences induce
homotopic maps of closed cells. -/
theorem mk_relLoopingMap_eq_of_section (k : ℕ) {n : ℕ}
    {U₀ X₀ U X U' X' : NUpleSimplicialSpace.{u} (n + k)} {u₀ : U₀ ⟶ X₀} {u : U ⟶ X}
    {u' : U' ⟶ X'} {s : U₀ ⟶ U} {t : X₀ ⟶ X} (hst : u₀ ≫ t = s ≫ u) {a a' : U ⟶ U'}
    {b b' : X ⟶ X'} (h : u ≫ b = a ≫ u') (h' : u ≫ b' = a' ≫ u') (hs : s ≫ a = s ≫ a')
    (ht : t ≫ b = t ≫ b') (kU₀ : ∀ M, SSet.KanComplex (U₀.obj M))
    (kX₀ : ∀ M, SSet.KanComplex (X₀.obj M)) (kU : ∀ M, SSet.KanComplex (U.obj M))
    (kX : ∀ M, SSet.KanComplex (X.obj M)) (kU' : ∀ M, SSet.KanComplex (U'.obj M))
    (kX' : ∀ M, SSet.KanComplex (X'.obj M)) (ws : ∀ M, IsWeakEquivalence (s.app M))
    (wt : ∀ M, IsWeakEquivalence (t.app M)) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    HomotopyClass.mk ((relLoopingMap k a b h).app K) =
      HomotopyClass.mk ((relLoopingMap k a' b' h').app K) := by
  have := kanComplex_relLooping_obj k u' kU' kX' K
  have hw := isWeakEquivalence_relLoopingMap_app k s t hst kU₀ kX₀ kU kX ws wt K
  refine (hw _).1 ?_
  rw [HomotopyClass.precomp_mk, HomotopyClass.precomp_mk, ← NatTrans.comp_app,
    ← NatTrans.comp_app]
  have w₁ : u₀ ≫ t ≫ b = (s ≫ a) ≫ u' := by
    rw [← Category.assoc, hst, Category.assoc, h, Category.assoc]
  have w₂ : u₀ ≫ t ≫ b' = (s ≫ a') ≫ u' := by
    rw [← Category.assoc, hst, Category.assoc, h', Category.assoc]
  rw [← relLoopingMap_comp k s t hst a b h w₁, ← relLoopingMap_comp k s t hst a' b' h' w₂,
    relLoopingMap_congr k w₁ hs ht]

end FusionFieldTheory
