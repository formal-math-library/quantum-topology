/-
Composition witnesses with their vertices on given legs.
-/
import Canon.Bridge.Proofs.HigherCat.Looping.HomotopyIso
import Canon.Lemmas.HigherCat.ClosedCells
import Canon.Lemmas.HigherCat.PathArrow

/-!
# Arrows and composition witnesses with their vertices on legs

A leg of a multisimplicial space `W` is a map into its space of objects, as the objects of the
source of closed cells or a single object.  The arrows and the composable pairs with their
vertices on given legs, up to paths, receive those of a space mapped to `W` between objects lying
on the legs, and for a weak equivalence and contractible legs this is a weak equivalence.  So a
cell cut along a slice, whose outer slices are empty and whose middle slice is joined by a path to
an object, is read among the composition witnesses between three objects.

## Main definitions

* `FusionFieldTheory.Handles.legsHom`, `FusionFieldTheory.Handles.legsComp`: the spaces.
* `FusionFieldTheory.Handles.toLegsHom`, `FusionFieldTheory.Handles.toLegsComp`: the comparisons.
* `FusionFieldTheory.Handles.legsArrow`, `FusionFieldTheory.Handles.legsTriangle`: the points of
  cells with paths from their vertices to the legs.

## Main results

* `FusionFieldTheory.Handles.isWeakEquivalence_toLegsComp_app`.
* `FusionFieldTheory.Handles.legsArrow_const`: with constant paths it is a vertex with a constant
  path, as the closed cells have.
* `FusionFieldTheory.Handles.legsTriangle_first`, `FusionFieldTheory.Handles.legsTriangle_second`,
  `FusionFieldTheory.Handles.legsTriangle_composite`: the sides of a point are those of the cell.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace FusionFieldTheory.Handles

open HigherCat HigherCat.NUpleSimplicialSpace

variable {n : ℕ} {X W : NUpleSimplicialSpace.{u} (n + 1)}
  {F G H : (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  (f : F ⟶ W.curry _⦋0⦌) (g : G ⟶ W.curry _⦋0⦌) (h : H ⟶ W.curry _⦋0⦌)

/-- The three vertices of the triangles. -/
abbrev triangleCorners (W : NUpleSimplicialSpace.{u} (n + 1)) :
    W.curry _⦋2⦌ ⟶ W.curry _⦋0⦌ ⊗ (W.curry _⦋0⦌ ⊗ W.curry _⦋0⦌) :=
  lift (W.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op)
    (lift (W.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op)
      (W.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op))

/-- The arrows with their ends on two legs. -/
def legsHom : NUpleSimplicialSpace.{u} n :=
  hoPullbackFunctor W.ends (f ⊗ₘ g)

/-- The triangles with their vertices on three legs. -/
def legsComp : NUpleSimplicialSpace.{u} n :=
  hoPullbackFunctor (triangleCorners W) (f ⊗ₘ (g ⊗ₘ h))

/-- The first side. -/
def legsFirst : legsComp f g h ⟶ legsHom f g :=
  hoPullbackFunctor.map (W.curry.δ 2) (lift (fst _ _) (snd _ _ ≫ fst _ _))
    (lift (fst _ _) (snd _ _ ≫ fst _ _))
    (by
      ext : 1 <;> simp [triangleCorners, ends, SimplicialObject.δ, ← Functor.map_comp, ← op_comp,
        SimplexCategory.const_comp] <;> rfl)
    (by ext : 1 <;> simp)

/-- The second side. -/
def legsSecond : legsComp f g h ⟶ legsHom g h :=
  hoPullbackFunctor.map (W.curry.δ 0) (snd _ _) (snd _ _)
    (by
      ext : 1 <;> simp [triangleCorners, ends, SimplicialObject.δ, ← Functor.map_comp, ← op_comp,
        SimplexCategory.const_comp] <;> rfl)
    (by ext : 1 <;> simp)

/-- The long side. -/
def legsComposite : legsComp f g h ⟶ legsHom f h :=
  hoPullbackFunctor.map (W.curry.δ 1) (lift (fst _ _) (snd _ _ ≫ snd _ _))
    (lift (fst _ _) (snd _ _ ≫ snd _ _))
    (by
      ext : 1 <;> simp [triangleCorners, ends, SimplicialObject.δ, ← Functor.map_comp, ← op_comp,
        SimplexCategory.const_comp] <;> rfl)
    (by ext : 1 <;> simp)

variable {f g h} (Φ : X ⟶ W) {x y z : X.Obj}
  {a : (Functor.const _).obj Δ[0] ⟶ F} {b : (Functor.const _).obj Δ[0] ⟶ G}
  {c : (Functor.const _).obj Δ[0] ⟶ H}
  (ha : a ≫ f = X.objPoint x ≫ (curryMap Φ).app (op ⦋0⦌))
  (hb : b ≫ g = X.objPoint y ≫ (curryMap Φ).app (op ⦋0⦌))
  (hc : c ≫ h = X.objPoint z ≫ (curryMap Φ).app (op ⦋0⦌))

/-- The comparison of arrows. -/
def toLegsHom : X.homSpace x y ⟶ legsHom f g :=
  hoPullbackFunctor.map ((curryMap Φ).app (op ⦋1⦌)) (lift a b)
    ((curryMap Φ).app (op ⦋0⦌) ⊗ₘ (curryMap Φ).app (op ⦋0⦌))
    (ends_comp_tensorHom Φ)
    (by
      ext : 1
      · simp [ha]
      · simp [hb])

/-- The comparison of composition witnesses. -/
def toLegsComp : X.compSpace x y z ⟶ legsComp f g h :=
  hoPullbackFunctor.map ((curryMap Φ).app (op ⦋2⦌)) (lift a (lift b c))
    ((curryMap Φ).app (op ⦋0⦌) ⊗ₘ ((curryMap Φ).app (op ⦋0⦌) ⊗ₘ (curryMap Φ).app (op ⦋0⦌)))
    (by
      ext : 1
      · simp [triangleCorners]
      · ext : 1 <;> simp [triangleCorners])
    (by
      ext : 1
      · simp [ha]
      · ext : 1 <;> simp [hb, hc])

/-- The comparisons respect the first sides. -/
theorem toLegsComp_comp_legsFirst :
    toLegsComp Φ ha hb hc ≫ legsFirst f g h = X.compFirst x y z ≫ toLegsHom Φ ha hb := by
  refine hoPullbackFunctor.map_comp_eq _ _ _ _ _ _ _ _ ?_ ?_ ?_
  · exact (curryMap_naturality Φ _).symm
  · ext : 1 <;> simp
  · ext : 1 <;> simp

/-- The comparisons respect the second sides. -/
theorem toLegsComp_comp_legsSecond :
    toLegsComp Φ ha hb hc ≫ legsSecond f g h = X.compSecond x y z ≫ toLegsHom Φ hb hc := by
  refine hoPullbackFunctor.map_comp_eq _ _ _ _ _ _ _ _ ?_ ?_ ?_
  · exact (curryMap_naturality Φ _).symm
  · ext : 1 <;> simp
  · ext : 1 <;> simp

/-- The comparisons respect the long sides. -/
theorem toLegsComp_comp_legsComposite :
    toLegsComp Φ ha hb hc ≫ legsComposite f g h =
      X.compComposite x y z ≫ toLegsHom Φ ha hc := by
  refine hoPullbackFunctor.map_comp_eq _ _ _ _ _ _ _ _ ?_ ?_ ?_
  · exact (curryMap_naturality Φ _).symm
  · ext : 1 <;> simp
  · ext : 1 <;> simp

variable (f g h) in
/-- The arrows on legs are levelwise Kan complexes. -/
theorem kanComplex_legsHom_obj (kW : ∀ M, SSet.KanComplex (W.obj M))
    (kF : ∀ K, SSet.KanComplex (F.obj K)) (kG : ∀ K, SSet.KanComplex (G.obj K))
    (K : (Fin n → SimplexCategory)ᵒᵖ) : SSet.KanComplex ((legsHom f g).obj K) := by
  have : SSet.KanComplex ((W.curry _⦋1⦌).obj K) := kW _
  have : SSet.KanComplex ((W.curry _⦋0⦌).obj K) := kW _
  have := kF K
  have := kG K
  have : SSet.KanComplex ((F ⊗ G).obj K) := kanComplex_tensor (F.obj K) (G.obj K)
  have : SSet.KanComplex ((W.curry _⦋0⦌ ⊗ W.curry _⦋0⦌).obj K) :=
    kanComplex_tensor ((W.curry _⦋0⦌).obj K) ((W.curry _⦋0⦌).obj K)
  exact kanComplex_hoPullback (W.ends.app K) ((f ⊗ₘ g).app K)

variable (f g h) in
/-- The triangles on legs are levelwise Kan complexes. -/
theorem kanComplex_legsComp_obj (kW : ∀ M, SSet.KanComplex (W.obj M))
    (kF : ∀ K, SSet.KanComplex (F.obj K)) (kG : ∀ K, SSet.KanComplex (G.obj K))
    (kH : ∀ K, SSet.KanComplex (H.obj K))
    (K : (Fin n → SimplexCategory)ᵒᵖ) : SSet.KanComplex ((legsComp f g h).obj K) := by
  have : SSet.KanComplex ((W.curry _⦋2⦌).obj K) := kW _
  have : SSet.KanComplex ((W.curry _⦋0⦌).obj K) := kW _
  have := kF K
  have := kG K
  have := kH K
  have : SSet.KanComplex ((G ⊗ H).obj K) := kanComplex_tensor (G.obj K) (H.obj K)
  have : SSet.KanComplex ((F ⊗ (G ⊗ H)).obj K) := kanComplex_tensor (F.obj K) ((G ⊗ H).obj K)
  have : SSet.KanComplex ((W.curry _⦋0⦌ ⊗ W.curry _⦋0⦌).obj K) :=
    kanComplex_tensor ((W.curry _⦋0⦌).obj K) ((W.curry _⦋0⦌).obj K)
  have : SSet.KanComplex ((W.curry _⦋0⦌ ⊗ (W.curry _⦋0⦌ ⊗ W.curry _⦋0⦌)).obj K) :=
    kanComplex_tensor ((W.curry _⦋0⦌).obj K) ((W.curry _⦋0⦌ ⊗ W.curry _⦋0⦌).obj K)
  exact kanComplex_hoPullback ((triangleCorners W).app K) ((f ⊗ₘ (g ⊗ₘ h)).app K)

variable (kX : ∀ M, SSet.KanComplex (X.obj M)) (kW : ∀ M, SSet.KanComplex (W.obj M))
  (hΦ : ∀ M, IsWeakEquivalence (Φ.app M))
  (kF : ∀ K, SSet.KanComplex (F.obj K)) (cF : ∀ K, IsWeakEquivalence (toUnit (F.obj K)))
  (kG : ∀ K, SSet.KanComplex (G.obj K)) (cG : ∀ K, IsWeakEquivalence (toUnit (G.obj K)))
  (kH : ∀ K, SSet.KanComplex (H.obj K)) (cH : ∀ K, IsWeakEquivalence (toUnit (H.obj K)))

include kX kW hΦ kF cF kG cG in
/-- The comparison of arrows is a weak equivalence. -/
theorem isWeakEquivalence_toLegsHom_app (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((toLegsHom Φ ha hb).app K) := by
  have : SSet.KanComplex ((X.curry _⦋1⦌).obj K) := kX _
  have : SSet.KanComplex ((X.curry _⦋0⦌).obj K) := kX _
  have : SSet.KanComplex ((W.curry _⦋1⦌).obj K) := kW _
  have : SSet.KanComplex ((W.curry _⦋0⦌).obj K) := kW _
  have := kF K
  have := kG K
  have : SSet.KanComplex ((X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).obj K) :=
    kanComplex_tensor ((X.curry _⦋0⦌).obj K) ((X.curry _⦋0⦌).obj K)
  have : SSet.KanComplex ((W.curry _⦋0⦌ ⊗ W.curry _⦋0⦌).obj K) :=
    kanComplex_tensor ((W.curry _⦋0⦌).obj K) ((W.curry _⦋0⦌).obj K)
  have : SSet.KanComplex ((F ⊗ G).obj K) := kanComplex_tensor (F.obj K) (G.obj K)
  have : SSet.KanComplex (((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
      (Δ[0] : SSet.{u})).obj K) := kanComplex_stdSimplex_zero
  have : SSet.KanComplex ((X.curry _⦋0⦌).obj K ⊗ (X.curry _⦋0⦌).obj K) :=
    kanComplex_tensor ((X.curry _⦋0⦌).obj K) ((X.curry _⦋0⦌).obj K)
  have : SSet.KanComplex ((W.curry _⦋0⦌).obj K ⊗ (W.curry _⦋0⦌).obj K) :=
    kanComplex_tensor ((W.curry _⦋0⦌).obj K) ((W.curry _⦋0⦌).obj K)
  have h₀ : IsWeakEquivalence (((curryMap Φ).app (op ⦋0⦌)).app K) := hΦ _
  have h₃ : IsWeakEquivalence ((lift a b).app K) :=
    isWeakEquivalence_lift_of_isWeakEquivalence_toUnit (a.app K) (b.app K) (cF K) (cG K)
  dsimp only [toLegsHom, hoPullbackFunctor.map]
  exact isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (hΦ _) h₃
    (isWeakEquivalence_tensorHom_of_kanComplex h₀ h₀) _ _

include kX kW hΦ kF cF kG cG kH cH in
/-- The comparison of composition witnesses is a weak equivalence. -/
theorem isWeakEquivalence_toLegsComp_app (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((toLegsComp Φ ha hb hc).app K) := by
  have : SSet.KanComplex ((X.curry _⦋2⦌).obj K) := kX _
  have : SSet.KanComplex ((X.curry _⦋0⦌).obj K) := kX _
  have : SSet.KanComplex ((W.curry _⦋2⦌).obj K) := kW _
  have : SSet.KanComplex ((W.curry _⦋0⦌).obj K) := kW _
  have := kF K
  have := kG K
  have := kH K
  have : SSet.KanComplex ((X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).obj K) :=
    kanComplex_tensor ((X.curry _⦋0⦌).obj K) ((X.curry _⦋0⦌).obj K)
  have : SSet.KanComplex ((X.curry _⦋0⦌ ⊗ (X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌)).obj K) :=
    kanComplex_tensor ((X.curry _⦋0⦌).obj K) ((X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).obj K)
  have : SSet.KanComplex ((W.curry _⦋0⦌ ⊗ W.curry _⦋0⦌).obj K) :=
    kanComplex_tensor ((W.curry _⦋0⦌).obj K) ((W.curry _⦋0⦌).obj K)
  have : SSet.KanComplex ((W.curry _⦋0⦌ ⊗ (W.curry _⦋0⦌ ⊗ W.curry _⦋0⦌)).obj K) :=
    kanComplex_tensor ((W.curry _⦋0⦌).obj K) ((W.curry _⦋0⦌ ⊗ W.curry _⦋0⦌).obj K)
  have : SSet.KanComplex ((G ⊗ H).obj K) := kanComplex_tensor (G.obj K) (H.obj K)
  have : SSet.KanComplex ((F ⊗ (G ⊗ H)).obj K) := kanComplex_tensor (F.obj K) ((G ⊗ H).obj K)
  have : SSet.KanComplex (((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
      (Δ[0] : SSet.{u})).obj K) := kanComplex_stdSimplex_zero
  have : SSet.KanComplex ((X.curry _⦋0⦌).obj K ⊗ (X.curry _⦋0⦌).obj K) :=
    kanComplex_tensor ((X.curry _⦋0⦌).obj K) ((X.curry _⦋0⦌).obj K)
  have : SSet.KanComplex ((W.curry _⦋0⦌).obj K ⊗ (W.curry _⦋0⦌).obj K) :=
    kanComplex_tensor ((W.curry _⦋0⦌).obj K) ((W.curry _⦋0⦌).obj K)
  have : SSet.KanComplex ((X.curry _⦋0⦌).obj K ⊗ (X.curry _⦋0⦌).obj K ⊗ (X.curry _⦋0⦌).obj K) :=
    kanComplex_tensor ((X.curry _⦋0⦌).obj K) ((X.curry _⦋0⦌).obj K ⊗ (X.curry _⦋0⦌).obj K)
  have : SSet.KanComplex ((W.curry _⦋0⦌).obj K ⊗ (W.curry _⦋0⦌).obj K ⊗ (W.curry _⦋0⦌).obj K) :=
    kanComplex_tensor ((W.curry _⦋0⦌).obj K) ((W.curry _⦋0⦌).obj K ⊗ (W.curry _⦋0⦌).obj K)
  have : IsIso (toUnit (Δ[0] : SSet.{u})) :=
    Limits.isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀ isTerminalTensorUnit _
  have h₀ : IsWeakEquivalence (((curryMap Φ).app (op ⦋0⦌)).app K) := hΦ _
  have h₃ : IsWeakEquivalence ((lift a (lift b c)).app K) :=
    isWeakEquivalence_lift_of_isWeakEquivalence_toUnit (a.app K) ((lift b c).app K) (cF K)
      ((isWeakEquivalence_lift_of_isWeakEquivalence_toUnit (b.app K) (c.app K) (cG K)
        (cH K)).of_comp_left ((congrArg IsWeakEquivalence (toUnit_unique _ _)).mp
          (isWeakEquivalence_of_isIso (toUnit (Δ[0] : SSet.{u})))))
  dsimp only [toLegsComp, hoPullbackFunctor.map]
  exact isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (hΦ _) h₃
    (isWeakEquivalence_tensorHom_of_kanComplex h₀
      (isWeakEquivalence_tensorHom_of_kanComplex h₀ h₀)) _ _

/-! ### Points -/

variable {K : Fin n → SimplexCategory}

/-- An arrow with paths from its two vertices to the images of points of the legs. -/
def legsArrow (q : ((W.curry _⦋1⦌).obj (op K)) _⦋0⦌)
    (v : (F.obj (op K)) _⦋0⦌) (w : (G.obj (op K)) _⦋0⦌)
    (p r : Δ[1] ⟶ (W.curry _⦋0⦌).obj (op K))
    (hp₀ : intervalVertex 0 ≫ p =
      SSet.const (((W.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op K)).app (op ⦋0⦌) q))
    (hp₁ : intervalVertex 1 ≫ p = SSet.const ((f.app (op K)).app (op ⦋0⦌) v))
    (hr₀ : intervalVertex 0 ≫ r =
      SSet.const (((W.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op K)).app (op ⦋0⦌) q))
    (hr₁ : intervalVertex 1 ≫ r = SSet.const ((g.app (op K)).app (op ⦋0⦌) w)) :
    ((legsHom f g).obj (op K)) _⦋0⦌ :=
  SSet.yonedaEquiv (hoPullback.mk (f := W.ends.app (op K)) (g := (f ⊗ₘ g).app (op K))
    (SSet.const q) (lift (SSet.const v) (SSet.const w)) (pathSpace.ofHom (lift p r))
    (by
      refine Eq.trans ?_ ((pathSpace.ofHom_ev _ 0).trans (comp_lift _ _ _)).symm
      exact (comp_lift _ _ _).trans (congrArg₂ lift
        ((SSet.const_comp _ _).trans hp₀.symm) ((SSet.const_comp _ _).trans hr₀.symm)))
    (by
      refine Eq.trans ?_ ((pathSpace.ofHom_ev _ 1).trans (comp_lift _ _ _)).symm
      exact (lift_map _ _ _ _).trans (congrArg₂ lift
        ((SSet.const_comp _ _).trans hp₁.symm) ((SSet.const_comp _ _).trans hr₁.symm))))

/-- A triangle with paths from its three vertices to the images of points of the legs. -/
def legsTriangle (t : ((W.curry _⦋2⦌).obj (op K)) _⦋0⦌)
    (v : (F.obj (op K)) _⦋0⦌) (w : (G.obj (op K)) _⦋0⦌) (x : (H.obj (op K)) _⦋0⦌)
    (p r s : Δ[1] ⟶ (W.curry _⦋0⦌).obj (op K))
    (hp₀ : intervalVertex 0 ≫ p =
      SSet.const (((W.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op).app (op K)).app (op ⦋0⦌) t))
    (hp₁ : intervalVertex 1 ≫ p = SSet.const ((f.app (op K)).app (op ⦋0⦌) v))
    (hr₀ : intervalVertex 0 ≫ r =
      SSet.const (((W.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op).app (op K)).app (op ⦋0⦌) t))
    (hr₁ : intervalVertex 1 ≫ r = SSet.const ((g.app (op K)).app (op ⦋0⦌) w))
    (hs₀ : intervalVertex 0 ≫ s =
      SSet.const (((W.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op).app (op K)).app (op ⦋0⦌) t))
    (hs₁ : intervalVertex 1 ≫ s = SSet.const ((h.app (op K)).app (op ⦋0⦌) x)) :
    ((legsComp f g h).obj (op K)) _⦋0⦌ :=
  SSet.yonedaEquiv (hoPullback.mk (f := (triangleCorners W).app (op K))
    (g := (f ⊗ₘ (g ⊗ₘ h)).app (op K))
    (SSet.const t) (lift (SSet.const v) (lift (SSet.const w) (SSet.const x)))
    (pathSpace.ofHom (lift p (lift r s)))
    (by
      refine Eq.trans ?_ ((pathSpace.ofHom_ev _ 0).trans (comp_lift _ _ _)).symm
      exact (comp_lift _ _ _).trans (congrArg₂ lift ((SSet.const_comp _ _).trans hp₀.symm)
        (((comp_lift _ _ _).trans (congrArg₂ lift ((SSet.const_comp _ _).trans hr₀.symm)
          ((SSet.const_comp _ _).trans hs₀.symm))).trans (comp_lift _ _ _).symm)))
    (by
      refine Eq.trans ?_ ((pathSpace.ofHom_ev _ 1).trans (comp_lift _ _ _)).symm
      exact (lift_map _ _ _ _).trans (congrArg₂ lift ((SSet.const_comp _ _).trans hp₁.symm)
        (((lift_map _ _ _ _).trans (congrArg₂ lift ((SSet.const_comp _ _).trans hr₁.symm)
          ((SSet.const_comp _ _).trans hs₁.symm))).trans (comp_lift _ _ _).symm))))

/-- An arrow with constant paths to images of points of the legs is the vertex with a constant
path. -/
theorem legsArrow_const (q : ((W.curry _⦋1⦌).obj (op K)) _⦋0⦌)
    (y : ((F ⊗ G).obj (op K)) _⦋0⦌)
    (h : (W.ends.app (op K)).app (op ⦋0⦌) q = ((f ⊗ₘ g).app (op K)).app (op ⦋0⦌) y) :
    legsArrow (f := f) (g := g) q (((fst F G).app (op K)).app (op ⦋0⦌) y)
        (((snd F G).app (op K)).app (op ⦋0⦌) y)
        (SSet.const (((W.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op K)).app
          (op ⦋0⦌) q))
        (SSet.const (((W.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op K)).app
          (op ⦋0⦌) q))
        (SSet.comp_const _ _)
        ((SSet.comp_const _ _).trans (congrArg SSet.const
          (congrArg (fun z => ((fst (W.curry _⦋0⦌) (W.curry _⦋0⦌)).app (op K)).app (op ⦋0⦌) z) h)))
        (SSet.comp_const _ _)
        ((SSet.comp_const _ _).trans (congrArg SSet.const
          (congrArg (fun z =>
            ((snd (W.curry _⦋0⦌) (W.curry _⦋0⦌)).app (op K)).app (op ⦋0⦌) z) h))) =
      hoPullback.vertex (f := W.ends.app (op K)) (g := (f ⊗ₘ g).app (op K)) q y h := by
  refine congrArg SSet.yonedaEquiv ?_
  rw [hoPullback.lift_eq_mk]
  refine hoPullback.mk_congr _ _ rfl ?_ ?_
  · exact CartesianMonoidalCategory.hom_ext _ _
      ((lift_fst _ _).trans (SSet.const_comp y ((fst F G).app (op K))).symm)
      ((lift_snd _ _).trans (SSet.const_comp y ((snd F G).app (op K))).symm)
  · refine Eq.trans ?_ ((congrArg (· ≫ pathSpace.const _) (SSet.const_comp q _).symm).trans
      (Category.assoc _ _ _))
    refine Eq.trans (congrArg pathSpace.ofHom ?_) (pathSpace.const_comp_const _).symm
    exact CartesianMonoidalCategory.hom_ext _ _
      ((lift_fst _ _).trans ((SSet.const_comp ((W.ends.app (op K)).app (op ⦋0⦌) q)
        (fst ((W.curry _⦋0⦌).obj (op K)) ((W.curry _⦋0⦌).obj (op K)))).trans (congrArg SSet.const
        (congrArg (fun t : W.curry _⦋1⦌ ⟶ W.curry _⦋0⦌ => (t.app (op K)).app (op ⦋0⦌) q)
          (show W.ends ≫ fst _ _ = _ from lift_fst _ _)))).symm)
      ((lift_snd _ _).trans ((SSet.const_comp ((W.ends.app (op K)).app (op ⦋0⦌) q)
        (snd ((W.curry _⦋0⦌).obj (op K)) ((W.curry _⦋0⦌).obj (op K)))).trans (congrArg SSet.const
        (congrArg (fun t : W.curry _⦋1⦌ ⟶ W.curry _⦋0⦌ => (t.app (op K)).app (op ⦋0⦌) q)
          (show W.ends ≫ snd _ _ = _ from lift_snd _ _)))).symm)

/-- The vertex of a face is the vertex of the cell. -/
theorem vertex_face {a b c : SimplexCategory} {θ : b ⟶ c} {α : a ⟶ b} {β : a ⟶ c}
    (t : ((W.curry.obj (op c)).obj (op K)) _⦋0⦌) (e : β = α ≫ θ) :
    ((W.curry.map β.op).app (op K)).app (op ⦋0⦌) t =
      ((W.curry.map α.op).app (op K)).app (op ⦋0⦌)
        (((W.curry.map θ.op).app (op K)).app (op ⦋0⦌) t) := by
  subst e
  rw [op_comp, W.curry.map_comp]
  rfl

variable (t : ((W.curry _⦋2⦌).obj (op K)) _⦋0⦌)
  (v : (F.obj (op K)) _⦋0⦌) (w : (G.obj (op K)) _⦋0⦌) (x : (H.obj (op K)) _⦋0⦌)
  (p r s : Δ[1] ⟶ (W.curry _⦋0⦌).obj (op K))
  (hp₀ : intervalVertex 0 ≫ p =
    SSet.const (((W.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op).app (op K)).app (op ⦋0⦌) t))
  (hp₁ : intervalVertex 1 ≫ p = SSet.const ((f.app (op K)).app (op ⦋0⦌) v))
  (hr₀ : intervalVertex 0 ≫ r =
    SSet.const (((W.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op).app (op K)).app (op ⦋0⦌) t))
  (hr₁ : intervalVertex 1 ≫ r = SSet.const ((g.app (op K)).app (op ⦋0⦌) w))
  (hs₀ : intervalVertex 0 ≫ s =
    SSet.const (((W.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op).app (op K)).app (op ⦋0⦌) t))
  (hs₁ : intervalVertex 1 ≫ s = SSet.const ((h.app (op K)).app (op ⦋0⦌) x))

/-- The first side of a triangle with paths is the face with the first two paths. -/
theorem legsTriangle_first :
    ((legsFirst f g h).app (op K)).app (op ⦋0⦌)
        (legsTriangle t v w x p r s hp₀ hp₁ hr₀ hr₁ hs₀ hs₁) =
      legsArrow (f := f) (g := g) (((W.curry.δ 2).app (op K)).app (op ⦋0⦌) t) v w p r
        (hp₀.trans (congrArg SSet.const (vertex_face t (by decide))))
        hp₁
        (hr₀.trans (congrArg SSet.const (vertex_face t (by decide))))
        hr₁ := by
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  dsimp only [legsFirst, legsSecond, legsComposite, hoPullbackFunctor.map]
  erw [hoPullback.mk_map]
  refine hoPullback.mk_congr _ _ (SSet.const_comp _ _) ?_ ?_
  · exact (comp_lift _ _ _).trans (congrArg₂ lift (lift_fst _ _)
      ((lift_snd_assoc _ _ _).trans (lift_fst _ _)))
  · exact (pathSpace.ofHom_map _ _).trans (congrArg pathSpace.ofHom
      ((comp_lift _ _ _).trans (congrArg₂ lift (lift_fst _ _)
        ((lift_snd_assoc _ _ _).trans (lift_fst _ _)))))

/-- The second side of a triangle with paths is the face with the last two paths. -/
theorem legsTriangle_second :
    ((legsSecond f g h).app (op K)).app (op ⦋0⦌)
        (legsTriangle t v w x p r s hp₀ hp₁ hr₀ hr₁ hs₀ hs₁) =
      legsArrow (f := g) (g := h) (((W.curry.δ 0).app (op K)).app (op ⦋0⦌) t) w x r s
        (hr₀.trans (congrArg SSet.const (vertex_face t (by decide))))
        hr₁
        (hs₀.trans (congrArg SSet.const (vertex_face t (by decide))))
        hs₁ := by
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  dsimp only [legsFirst, legsSecond, legsComposite, hoPullbackFunctor.map]
  erw [hoPullback.mk_map]
  refine hoPullback.mk_congr _ _ (SSet.const_comp _ _) ?_ ?_
  · exact lift_snd _ _
  · exact (pathSpace.ofHom_map _ _).trans (congrArg pathSpace.ofHom
      (lift_snd _ _))

/-- The long side of a triangle with paths is the face with the outer two paths. -/
theorem legsTriangle_composite :
    ((legsComposite f g h).app (op K)).app (op ⦋0⦌)
        (legsTriangle t v w x p r s hp₀ hp₁ hr₀ hr₁ hs₀ hs₁) =
      legsArrow (f := f) (g := h) (((W.curry.δ 1).app (op K)).app (op ⦋0⦌) t) v x p s
        (hp₀.trans (congrArg SSet.const (vertex_face t (by decide))))
        hp₁
        (hs₀.trans (congrArg SSet.const (vertex_face t (by decide))))
        hs₁ := by
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  dsimp only [legsFirst, legsSecond, legsComposite, hoPullbackFunctor.map]
  erw [hoPullback.mk_map]
  refine hoPullback.mk_congr _ _ (SSet.const_comp _ _) ?_ ?_
  · exact (comp_lift _ _ _).trans (congrArg₂ lift (lift_fst _ _)
      ((lift_snd_assoc _ _ _).trans (lift_snd _ _)))
  · exact (pathSpace.ofHom_map _ _).trans (congrArg pathSpace.ofHom
      ((comp_lift _ _ _).trans (congrArg₂ lift (lift_fst _ _)
        ((lift_snd_assoc _ _ _).trans (lift_snd _ _)))))

end FusionFieldTheory.Handles
