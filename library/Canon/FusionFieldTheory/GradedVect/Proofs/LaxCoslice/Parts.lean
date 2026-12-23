import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.Restrict
import Canon.FusionFieldTheory.Proofs.LaxCoslice.SquareComponents
import Canon.Lemmas.HigherCat.SegalSpaceInvariance

/-!
# The two sides of an invertible arrow

In a cartesian target with complete horizontal and vertical lines, squares move invertible edges
to the opposite side. Hence both sides of an invertible arrow of the total simplicial space are
invertible: a triangle with degenerate long side gives a one-sided inverse of the side, and a
rectangle built on a second triangle gives the other one.

## Main results

* `FusionFieldTheory.Codiagonal.isInvertible_horEdge`
* `FusionFieldTheory.Codiagonal.isInvertible_verEdge`
-/

open CategoryTheory Simplicial Opposite HigherCat HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen
open CobordismLow.Local (Index IsTarget model vertexIndex)

noncomputable section

namespace FusionFieldTheory.Codiagonal

/-- The horizontal line. -/
def horIndex : SimplexCategory ⥤ (Fin 2 → SimplexCategory) where
  obj a := pairIndex a ⦋0⦌
  map f := pairHom f (𝟙 _)
  map_id a := pairHom_id a _
  map_comp f g := ((pairHom_comp f (𝟙 _) g (𝟙 _)).trans (by rw [Category.id_comp])).symm

/-- The vertical line. -/
def verIndex : SimplexCategory ⥤ (Fin 2 → SimplexCategory) where
  obj b := pairIndex ⦋0⦌ b
  map g := pairHom (𝟙 _) g
  map_id b := pairHom_id _ b
  map_comp f g := ((pairHom_comp (𝟙 _) f (𝟙 _) g).trans (by rw [Category.id_comp])).symm

/-- The horizontal simplicial space of the replacement at one label. -/
abbrev horizontal (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (r : ℕ) :
    SimplicialObject SSet.{0} :=
  horIndex.op ⋙ levels C r

/-- The vertical simplicial space of the replacement at one label. -/
abbrev vertical (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (r : ℕ) :
    SimplicialObject SSet.{0} :=
  verIndex.op ⋙ levels C r

/-- The horizontal line as a slice. -/
def horIndexIso : horIndex ≅ sliceFunctor (0 : Fin 2) (zeroIndex 2) :=
  NatIso.ofComponents (fun a ↦ Pi.isoMk fun
    | 0 => Iso.refl a
    | 1 => Iso.refl ⦋0⦌) fun {a b} f ↦ by
    funext i
    fin_cases i <;> rfl

/-- The vertical line as a slice. -/
def verIndexIso : verIndex ≅ sliceFunctor (1 : Fin 2) (zeroIndex 2) :=
  NatIso.ofComponents (fun a ↦ Pi.isoMk fun
    | 0 => Iso.refl ⦋0⦌
    | 1 => Iso.refl a) fun {a b} f ↦ by
    funext i
    fin_cases i <;> rfl

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {r : ℕ}

/-- A functor to bisimplicial spaces at one label maps to its replacement there. -/
def toLevels (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (r : ℕ) :
    C.obj (r : SegalGamma) ⟶ levels C r where
  app d := (Canon.InjectiveReplacement.unit (Functor.uncurry.obj C)).app ((r : SegalGamma), d)
  naturality d d' u := by
    let v : (CobordismLow.Local.Index.mk r d.unop) ⟶ CobordismLow.Local.Index.mk r d'.unop :=
      (𝟙 (CobordismLow.Local.Index.mk r d.unop).1, u)
    have h := (Canon.InjectiveReplacement.unit (Functor.uncurry.obj C)).naturality v
    have e : (Functor.uncurry.obj C).map v =
        (C.obj (r : SegalGamma)).map u := by
      change (C.map (𝟙 _)).app _ ≫ _ = _
      rw [CategoryTheory.Functor.map_id]
      exact Category.id_comp _
    rw [e] at h
    exact h

/-- The map to the replacement is a levelwise weak equivalence. -/
theorem isWeakEquivalence_toLevels (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (r : ℕ)
    (d : (Fin 2 → SimplexCategory)ᵒᵖ) : IsWeakEquivalence ((toLevels C r).app d) :=
  (Bridge.isWeakEquivalence_iff _).1
    (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _ _)

/-- A line of the replacement is complete when that of the target is. -/
theorem isCompleteSegalSpace_line (hC : IsTarget C)
    {K K' : SimplexCategory ⥤ (Fin 2 → SimplexCategory)}
    (τ : K ≅ K') (h : IsCompleteSegalSpace (K'.op ⋙ C.obj (r : SegalGamma))) :
    IsCompleteSegalSpace (K.op ⋙ levels C r) := by
  have e : IsCompleteSegalSpace (K'.op ⋙ C.obj (r : SegalGamma)) ↔
      IsCompleteSegalSpace (K'.op ⋙ levels C r) :=
    isCompleteSegalSpace_iff_of_isWeakEquivalence (Functor.whiskerLeft K'.op (toLevels C r))
      (fun _ ↦ isWeakEquivalence_toLevels C r _) (fun _ ↦ hC.kan ((r : SegalGamma), _))
      (fun _ ↦ kanComplex_level hC _)
  exact IsCompleteSegalSpace.of_iso (Functor.isoWhiskerRight (NatIso.op τ) (levels C r)) (e.1 h)

/-- The horizontal line of the replacement is complete. -/
theorem isCompleteSegalSpace_horizontal (hC : IsTarget C)
    (h : IsCompleteSegalSpace ((C.obj (r : SegalGamma)).slice 0 (zeroIndex 2))) :
    IsCompleteSegalSpace (horizontal C r) :=
  isCompleteSegalSpace_line hC horIndexIso h

/-- The vertical line of the replacement is complete. -/
theorem isCompleteSegalSpace_vertical (hC : IsTarget C)
    (h : IsCompleteSegalSpace ((C.obj (r : SegalGamma)).slice 1 (zeroIndex 2))) :
    IsCompleteSegalSpace (vertical C r) :=
  isCompleteSegalSpace_line hC verIndexIso h

/-- The cartesian squares in the replacement. -/
theorem isHomotopyPullback_level (hcart : IsCartesian C) (a b : ℕ) :
    IsHomotopyPullback
      (levMap C r (SimplexCategory.const ⦋0⦌ ⦋a⦌ 0) (𝟙 ⦋b⦌))
      (levMap C r (𝟙 ⦋a⦌) (SimplexCategory.const ⦋0⦌ ⦋b⦌ (Fin.last b)))
      (levMap C r (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋b⦌ (Fin.last b)))
      (levMap C r (SimplexCategory.const ⦋0⦌ ⦋a⦌ 0) (𝟙 ⦋0⦌)) := by
  let q := pairIndex ⦋a⦌ ⦋b⦌
  have h1 : vertexHom (colVertices q) = pairHom (SimplexCategory.const ⦋0⦌ ⦋a⦌ 0) (𝟙 ⦋b⦌) := by
    funext i; fin_cases i <;> rfl
  have h2 : vertexHom (rowVertices q) =
      pairHom (𝟙 ⦋a⦌) (SimplexCategory.const ⦋0⦌ ⦋b⦌ (Fin.last b)) := by
    funext i; fin_cases i <;> rfl
  have h3 : vertexHom (pointColVertices q) =
      pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋b⦌ (Fin.last b)) := by
    funext i
    fin_cases i
    · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦
        Subsingleton.elim (α := Fin 1) _ _))
    · rfl
  have h4 : vertexHom (pointRowVertices q) =
      pairHom (SimplexCategory.const ⦋0⦌ ⦋a⦌ 0) (𝟙 ⦋0⦌) := by
    funext i
    fin_cases i
    · rfl
    · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦
        Subsingleton.elim (α := Fin 1) _ _))
  have h := hcart r q
  simp only [CobordismLow.Local.uncurry_map_vertexIndex] at h
  simp only [h1, h2, h3, h4] at h
  exact (isHomotopyPullback_iff_of_isWeakEquivalence
    (ω := (toLevels C r).app (op q)) (α := (toLevels C r).app (op (pairIndex ⦋0⦌ ⦋b⦌)))
    (β := (toLevels C r).app (op (pairIndex ⦋a⦌ ⦋0⦌)))
    (γ := (toLevels C r).app (op (pairIndex ⦋0⦌ ⦋0⦌)))
    (isWeakEquivalence_toLevels C r _) (isWeakEquivalence_toLevels C r _)
    (isWeakEquivalence_toLevels C r _) (isWeakEquivalence_toLevels C r _)
    ((toLevels C r).naturality _) ((toLevels C r).naturality _) ((toLevels C r).naturality _)
    ((toLevels C r).naturality _) h.w ((levMap_comp _ _ _ _).trans (Eq.trans
      (by simp only [Category.id_comp, Category.comp_id]) (levMap_comp _ _ _ _).symm))).1 h

/-- Restriction along a split monomorphism of multi-indices is a Kan fibration. -/
theorem fibration_levMap (hC : IsTarget C) {a b a' b' : SimplexCategory} {f : a ⟶ a'}
    {g : b ⟶ b'} (s : a' ⟶ a) (t : b' ⟶ b) (hs : f ≫ s = 𝟙 a) (ht : g ≫ t = 𝟙 b) :
    Fibration (levMap C r f g) := by
  let d := Index.mk r (pairIndex a b)
  let u := vertexIndex r (pairHom f g)
  let v := vertexIndex r (pairHom s t)
  have h : v ≫ u = 𝟙 d := by
    rw [CobordismLow.Local.vertexIndex_comp, pairHom_comp, hs, ht, pairHom_id]
    rfl
  have : IsSplitMono (CobordismLow.Local.corepMap u) :=
    ⟨⟨⟨CobordismLow.Local.corepMap v, by
      rw [CobordismLow.Local.corepMap_comp, h]
      ext x l z
      exact Category.id_comp (z : d ⟶ x)⟩⟩⟩
  have := CobordismLow.Local.fibration_precomp_model (CobordismLow.Local.corepMap u) hC
  have e : levMap C r f g =
      (CobordismLow.Local.evalModel C (Index.mk r (pairIndex a' b'))).inv ≫
        Canon.mapSpace.precomp (CobordismLow.Local.corepMap u) (model C) ≫
          (CobordismLow.Local.evalModel C d).hom := by
    rw [CobordismLow.Local.precomp_evalModel, Iso.inv_hom_id_assoc]
    rfl
  rw [e]
  infer_instance

/-- The vertices of horizontal edges form a Kan fibration. -/
theorem fibration_levMap_vertex (hC : IsTarget C) (j : Fin 2) :
    Fibration (levMap C r (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) (𝟙 ⦋0⦌)) :=
  fibration_levMap hC (SimplexCategory.σ (0 : Fin 1)) (𝟙 _) (Subsingleton.elim _ _)
    (Category.id_comp _)

/-- The vertices of vertical edges form a Kan fibration. -/
theorem fibration_levMap_column (hC : IsTarget C) (j : Fin 2) :
    Fibration (levMap C r (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)) :=
  fibration_levMap hC (𝟙 _) (SimplexCategory.σ (0 : Fin 1)) (Category.id_comp _)
    (Subsingleton.elim _ _)

/-- An end of an invertible horizontal edge is a weak equivalence. -/
theorem isWeakEquivalence_horizontal_end (hH : IsCompleteSegalSpace (horizontal C r)) (j : Fin 2) :
    IsWeakEquivalence
      ((invSpace (horizontal C r)).ι ≫ levMap C r (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) (𝟙 ⦋0⦌)) := by
  have e : toInvSpace (horizontal C r) ≫ (invSpace (horizontal C r)).ι ≫
      (horizontal C r).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op = 𝟙 _ := by
    have h : SimplexCategory.const ⦋0⦌ ⦋1⦌ j ≫ SimplexCategory.σ 0 = 𝟙 _ := Subsingleton.elim _ _
    rw [toInvSpace_ι_assoc, SimplicialObject.σ, ← Functor.map_comp, ← op_comp, h, op_id,
      CategoryTheory.Functor.map_id]
  exact hH.2.of_comp_left (e ▸ isWeakEquivalence_id _)

/-- An end of an invertible vertical edge is a weak equivalence. -/
theorem isWeakEquivalence_vertical_end (hV : IsCompleteSegalSpace (vertical C r)) (j : Fin 2) :
    IsWeakEquivalence
      ((invSpace (vertical C r)).ι ≫ levMap C r (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)) := by
  have e : toInvSpace (vertical C r) ≫ (invSpace (vertical C r)).ι ≫
      (vertical C r).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op = 𝟙 _ := by
    have h : SimplexCategory.const ⦋0⦌ ⦋1⦌ j ≫ SimplexCategory.σ 0 = 𝟙 _ := Subsingleton.elim _ _
    rw [toInvSpace_ι_assoc, SimplicialObject.σ, ← Functor.map_comp, ← op_comp, h, op_id,
      CategoryTheory.Functor.map_id]
  exact hV.2.of_comp_left (e ▸ isWeakEquivalence_id _)

/-- An invertible arrow as a point of the space of invertible arrows. -/
theorem mem_invSpace_of_isInvertible {X : SimplicialObject SSet.{0}} {e : (X _⦋1⦌) _⦋0⦌}
    (he : IsInvertible X e) : e ∈ (invSpace X).obj (op ⦋0⦌) := fun i ↦ by
  have : SimplexCategory.const ⦋0⦌ ⦋0⦌ i = 𝟙 _ := Subsingleton.elim _ _
  simpa [this] using he

/-- Composite maps of levels at points. -/
theorem levMap_app {a b a' b' a'' b'' : SimplexCategory} (f : a ⟶ a') (g : b ⟶ b')
    (f' : a' ⟶ a'') (g' : b' ⟶ b'') (x : (level C r a'' b'') _⦋0⦌) :
    (levMap C r f g).app (op ⦋0⦌) ((levMap C r f' g').app (op ⦋0⦌) x) =
      (levMap C r (f ≫ f') (g ≫ g')).app (op ⦋0⦌) x :=
  congrArg (fun h ↦ h.app (op ⦋0⦌) x) (levMap_comp f g f' g')

/-- Maps of levels given by equal maps agree. -/
theorem levMap_app_congr {a b a' b' : SimplexCategory} {f f' : a ⟶ a'} {g g' : b ⟶ b'}
    (hf : f = f') (hg : g = g') (x : (level C r a' b') _⦋0⦌) :
    (levMap C r f g).app (op ⦋0⦌) x = (levMap C r f' g').app (op ⦋0⦌) x := by
  rw [hf, hg]

/-- Restriction followed by a map of levels at points. -/
theorem restrict_app {n a b a' b' : SimplexCategory} (f' : a' ⟶ n) (g' : b' ⟶ n)
    (h : IsBelow f' g') (f : a ⟶ a') (g : b ⟶ b') (x : ((total C r).obj (op n)) _⦋0⦌) :
    (levMap C r f g).app (op ⦋0⦌) ((restrict C r f' g' h).app (op ⦋0⦌) x) =
      (restrict C r (f ≫ f') (g ≫ g') (h.precomp f g)).app (op ⦋0⦌) x :=
  congrArg (fun h ↦ h.app (op ⦋0⦌) x) (restrict_levMap f' g' h f g)

/-- Restriction of a face at points. -/
theorem restrict_map_app {n n' a b : SimplexCategory} (φ : n ⟶ n') (f : a ⟶ n) (g : b ⟶ n)
    (h : IsBelow f g) (x : ((total C r).obj (op n')) _⦋0⦌) :
    (restrict C r f g h).app (op ⦋0⦌) (((total C r).map φ.op).app (op ⦋0⦌) x) =
      (restrict C r (f ≫ φ) (g ≫ φ) (h.postcomp φ)).app (op ⦋0⦌) x :=
  congrArg (fun h ↦ h.app (op ⦋0⦌) x) (map_restrict φ f g h)

/-- Restrictions to equal rectangles agree. -/
theorem restrict_app_congr {n a b : SimplexCategory} {f f' : a ⟶ n} {g g' : b ⟶ n}
    (hf : f = f') (hg : g = g') {h : IsBelow f g} {h' : IsBelow f' g'}
    (x : ((total C r).obj (op n)) _⦋0⦌) :
    (restrict C r f g h).app (op ⦋0⦌) x = (restrict C r f' g' h').app (op ⦋0⦌) x := by
  subst hf hg; rfl

variable (hC : IsTarget C) (hcart : IsCartesian C)
  (hH : IsCompleteSegalSpace (horizontal C r)) (hV : IsCompleteSegalSpace (vertical C r))
  (hL : IsSegalSpace (total C r))

include hC hcart hH in
/-- A square with invertible last row has an invertible first row. -/
theorem isInvertible_top (s : (level C r ⦋1⦌ ⦋1⦌) _⦋0⦌)
    (hs : IsInvertible (horizontal C r)
      ((levMap C r (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).app (op ⦋0⦌) s)) :
    IsInvertible (horizontal C r)
      ((levMap C r (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).app (op ⦋0⦌) s) := by
  have hK := fun a b ↦ kanComplex_level (r := r) hC (op (pairIndex a b))
  have := hK ⦋0⦌ ⦋0⦌; have := hK ⦋0⦌ ⦋1⦌; have := hK ⦋1⦌ ⦋0⦌
  have := kanComplex_invSpace hH.1.1
  let left := (levMap C r (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋1⦌)).app (op ⦋0⦌) s
  let d := (levMap C r (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋1⦌)).app (op ⦋0⦌) left
  have hdeg : ∀ j, IsInvertible (horizontal C r)
      ((levMap C r (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)).app (op ⦋0⦌) d) := fun j ↦ by
    have := isInvertible_degenerate (horizontal C r)
      ((levMap C r (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)).app (op ⦋0⦌) left)
    refine (congrArg (IsInvertible (horizontal C r)) ?_).mp this
    refine (levMap_app (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋0⦌) _ _ _).trans
      (Eq.trans ?_ (levMap_app _ _ _ _ _).symm)
    exact levMap_app_congr (by simp) (by simp) _
  have e : (levMap C r (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋1⦌)).app (op ⦋0⦌) d = left := by
    refine (levMap_app _ _ _ _ _).trans ?_
    refine (levMap_app _ _ _ _ _).trans (levMap_app_congr ?_ (by simp) _)
    ext i; fin_cases i; rfl
  have hsd : SSet.π₀.mk s = SSet.π₀.mk d :=
    π₀_mk_eq_of_square_right (isHomotopyPullback_level hcart 1 1) (invSpace (horizontal C r)).ι
      (isWeakEquivalence_horizontal_end hH 0) (y := ⟨_, mem_invSpace_of_isInvertible hs⟩)
      (y' := ⟨_, mem_invSpace_of_isInvertible (hdeg 1)⟩) rfl rfl e.symm
  exact (isInvertible_congr_of_π₀_mk_eq hH.1.1 (congrArg
    (SSet.mapπ₀ (levMap C r (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))) hsd)).2 (hdeg 0)

include hC hcart hV in
/-- A square with invertible first column has an invertible last column. -/
theorem isInvertible_right (s : (level C r ⦋1⦌ ⦋1⦌) _⦋0⦌)
    (hs : IsInvertible (vertical C r)
      ((levMap C r (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋1⦌)).app (op ⦋0⦌) s)) :
    IsInvertible (vertical C r)
      ((levMap C r (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋1⦌)).app (op ⦋0⦌) s) := by
  have hK := fun a b ↦ kanComplex_level (r := r) hC (op (pairIndex a b))
  have := hK ⦋0⦌ ⦋0⦌; have := hK ⦋0⦌ ⦋1⦌; have := hK ⦋1⦌ ⦋0⦌
  have := kanComplex_invSpace hV.1.1
  let bottom := (levMap C r (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).app (op ⦋0⦌) s
  let d := (levMap C r (𝟙 ⦋1⦌) (SimplexCategory.σ (0 : Fin 1))).app (op ⦋0⦌) bottom
  have hdeg : ∀ j, IsInvertible (vertical C r)
      ((levMap C r (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) (𝟙 ⦋1⦌)).app (op ⦋0⦌) d) := fun j ↦ by
    have := isInvertible_degenerate (vertical C r)
      ((levMap C r (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) (𝟙 ⦋0⦌)).app (op ⦋0⦌) bottom)
    refine (congrArg (IsInvertible (vertical C r)) ?_).mp this
    refine (levMap_app (𝟙 ⦋0⦌) (SimplexCategory.σ (0 : Fin 1)) _ _ _).trans
      (Eq.trans ?_ (levMap_app _ _ _ _ _).symm)
    exact levMap_app_congr (by simp) (by simp) _
  have e : (levMap C r (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).app (op ⦋0⦌) d = bottom := by
    refine (levMap_app _ _ _ _ _).trans ?_
    refine (levMap_app _ _ _ _ _).trans (levMap_app_congr (by simp) ?_ _)
    ext i; fin_cases i; rfl
  have hsd : SSet.π₀.mk s = SSet.π₀.mk d :=
    π₀_mk_eq_of_square_left (isHomotopyPullback_level hcart 1 1) (invSpace (vertical C r)).ι
      (isWeakEquivalence_vertical_end hV 1) (x := ⟨_, mem_invSpace_of_isInvertible hs⟩)
      (x' := ⟨_, mem_invSpace_of_isInvertible (hdeg 0)⟩) rfl rfl e.symm
  exact (isInvertible_congr_of_π₀_mk_eq hV.1.1 (congrArg
    (SSet.mapπ₀ (levMap C r (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋1⦌))) hsd)).2 (hdeg 1)

/-- The horizontal side of a degenerate arrow is degenerate. -/
theorem isInvertible_horEdge_σ (x : ((total C r) _⦋0⦌) _⦋0⦌) :
    IsInvertible (horizontal C r)
      ((horEdge C r).app (op ⦋0⦌) (((total C r).σ 0).app (op ⦋0⦌) x)) := by
  refine (congrArg (IsInvertible (horizontal C r)) ?_).mp (isInvertible_degenerate _
    ((restrict C r (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_point _ _)).app (op ⦋0⦌) x))
  refine (restrict_app _ _ _ (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋0⦌) x).trans
    (Eq.trans ?_ (restrict_map_app (SimplexCategory.σ (0 : Fin 1)) _ _ _ x).symm)
  exact restrict_app_congr (by simp) (Subsingleton.elim _ _) _

/-- The vertical side of a degenerate arrow is degenerate. -/
theorem isInvertible_verEdge_σ (x : ((total C r) _⦋0⦌) _⦋0⦌) :
    IsInvertible (vertical C r)
      ((verEdge C r).app (op ⦋0⦌) (((total C r).σ 0).app (op ⦋0⦌) x)) := by
  refine (congrArg (IsInvertible (vertical C r)) ?_).mp (isInvertible_degenerate _
    ((restrict C r (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_point _ _)).app (op ⦋0⦌) x))
  refine (restrict_app _ _ _ (𝟙 ⦋0⦌) (SimplexCategory.σ (0 : Fin 1)) x).trans
    (Eq.trans ?_ (restrict_map_app (SimplexCategory.σ (0 : Fin 1)) _ _ _ x).symm)
  exact restrict_app_congr (Subsingleton.elim _ _) (by simp) _

include hC hcart hH hL in
/-- The horizontal side of an invertible arrow is invertible. -/
theorem isInvertible_horEdge {e : ((total C r) _⦋1⦌) _⦋0⦌} (he : IsInvertible (total C r) e) :
    IsInvertible (horizontal C r) ((horEdge C r).app (op ⦋0⦌) e) := by
  have hK := fun a b ↦ kanComplex_level (r := r) hC (op (pairIndex a b))
  have := hK ⦋0⦌ ⦋0⦌; have := hK ⦋0⦌ ⦋1⦌; have := hK ⦋1⦌ ⦋0⦌; have := hK ⦋2⦌ ⦋0⦌
  have := hL.1 1
  obtain ⟨t, ht₂, ht₁⟩ := (exists_triangles_of_isInvertible he).1
  have i₂ := (isInvertible_congr_of_π₀_mk_eq hL.1 ht₂).2 he
  have i₁ := (isInvertible_congr_of_π₀_mk_eq hL.1 ht₁).2 (isInvertible_degenerate _ _)
  have i₀ := isInvertible_δ_zero_of_triangle hL t i₂ i₁
  obtain ⟨u₀, hu₂, hu₁⟩ := (exists_triangles_of_isInvertible i₀).1
  have := hL.1 2
  have := fibration_total_δ (r := r) hC (2 : Fin 3)
  obtain ⟨u₁, hu₁'⟩ : ∃ u' : ((total C r) _⦋2⦌) _⦋0⦌,
      ((total C r).δ 2).app (op ⦋0⦌) u' = ((total C r).δ 0).app (op ⦋0⦌) t ∧
      IsInvertible (horizontal C r)
        ((horEdge C r).app (op ⦋0⦌) (((total C r).δ 1).app (op ⦋0⦌) u')) := by
    obtain ⟨u', hu', hu''⟩ := exists_app_eq_π₀_mk_eq ((total C r).δ 2) u₀ _ hu₂
    exact ⟨u', hu', (isInvertible_congr_of_π₀_mk_eq hH.1.1 (congrArg (SSet.mapπ₀ (horEdge C r))
      ((congrArg (SSet.mapπ₀ ((total C r).δ 1)) hu'').trans hu₁))).2 (isInvertible_horEdge_σ _)⟩
  let T := (restrict C r (𝟙 ⦋2⦌) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) (isBelow_const_zero _ _)).app
    (op ⦋0⦌) t
  have hT₁ : IsInvertible (horizontal C r)
      (((horizontal C r).δ 1).app (op ⦋0⦌) T) := by
    refine (congrArg (IsInvertible (horizontal C r)) ?_).mp
      ((isInvertible_congr_of_π₀_mk_eq hH.1.1 (congrArg (SSet.mapπ₀ (horEdge C r)) ht₁)).2
        (isInvertible_horEdge_σ _))
    refine (restrict_map_app (SimplexCategory.δ (1 : Fin 3)) _ _ _ t).trans
      (Eq.trans ?_ (restrict_app _ _ _ (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋0⦌) t).symm)
    exact restrict_app_congr (by simp) (by ext i; fin_cases i; rfl) _
  have hT₂ : (horEdge C r).app (op ⦋0⦌) (((total C r).δ 2).app (op ⦋0⦌) t) =
      ((horizontal C r).δ 2).app (op ⦋0⦌) T := by
    refine (restrict_map_app (SimplexCategory.δ (2 : Fin 3)) _ _ _ t).trans
      (Eq.trans ?_ (restrict_app _ _ _ (SimplexCategory.δ (2 : Fin 3)) (𝟙 ⦋0⦌) t).symm)
    exact restrict_app_congr (by simp) (by ext i; fin_cases i; rfl) _
  let left := (restrict C r (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) (SimplexCategory.δ (2 : Fin 3))
    (by intro x y; fin_cases x <;> fin_cases y <;> decide)).app (op ⦋0⦌) t
  let bottom := (restrict C r (𝟙 ⦋2⦌) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0)
    (isBelow_const_zero _ _)).app (op ⦋0⦌) u₁
  let S := (restrict C r (SimplexCategory.δ (0 : Fin 3)) (SimplexCategory.δ (2 : Fin 3))
    (by intro x y; fin_cases x <;> fin_cases y <;> decide)).app (op ⦋0⦌) t
  have hlb : (levMap C r (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1))).app (op ⦋0⦌) left =
      (levMap C r (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) (𝟙 ⦋0⦌)).app (op ⦋0⦌) bottom := by
    have key := congrArg (fun z ↦ (restrict C r (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (fun _ _ ↦ le_rfl)).app (op ⦋0⦌) z) hu₁'.1
    refine (restrict_app _ _ _ _ _ t).trans (Eq.trans ?_ (restrict_app _ _ _ _ _ u₁).symm)
    refine Eq.trans ?_ ((key.symm.trans (restrict_map_app _ _ _ _ u₁)).trans
      (restrict_app_congr ?_ ?_ _))
    · refine Eq.trans ?_ (restrict_map_app _ _ _ _ t).symm
      exact restrict_app_congr (by ext i; fin_cases i; rfl) (by ext i; fin_cases i; rfl) _
    · ext i; fin_cases i; rfl
    · ext i; fin_cases i; rfl
  obtain ⟨w, hwl, hwb, hwS⟩ := exists_filler_of_square (isHomotopyPullback_level hcart 2 1)
    (isHomotopyPullback_level hcart 1 1)
    (levMap C r (SimplexCategory.δ (2 : Fin 3)) (𝟙 ⦋1⦌)) (𝟙 _)
    (levMap C r (SimplexCategory.δ (2 : Fin 3)) (𝟙 ⦋0⦌)) (𝟙 _)
    (by rw [Category.comp_id, levMap_comp]; congr 1)
    (by rw [levMap_comp, levMap_comp]; congr 1)
    (by rw [Category.comp_id, Category.id_comp])
    (by rw [Category.comp_id, levMap_comp]; congr 1)
    hlb (s := S)
    (by
      refine (restrict_app _ _ _ _ _ t).trans (restrict_app_congr ?_ ?_ _)
      · ext i; fin_cases i; rfl
      · simp)
    (by
      refine (restrict_app _ _ _ _ _ t).trans
        (Eq.trans ?_ (restrict_app _ _ _ _ _ u₁).symm)
      have key := congrArg (fun z ↦ (horEdge C r).app (op ⦋0⦌) z) hu₁'.1
      refine Eq.trans ?_ ((key.symm.trans (restrict_map_app _ _ _ _ u₁)).trans
        (restrict_app_congr (by simp) (by ext i; fin_cases i; rfl) _))
      refine Eq.trans ?_ (restrict_map_app _ _ _ _ t).symm
      exact restrict_app_congr (by simp) (by ext i; fin_cases i; rfl) _)
  let T' := (levMap C r (𝟙 ⦋2⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).app (op ⦋0⦌) w
  have hT'₁ : IsInvertible (horizontal C r) (((horizontal C r).δ 1).app (op ⦋0⦌) T') := by
    have hb : IsInvertible (horizontal C r)
        (((horizontal C r).δ 1).app (op ⦋0⦌) bottom) := by
      refine (congrArg (IsInvertible (horizontal C r)) ?_).mp hu₁'.2
      refine (restrict_map_app _ _ _ _ u₁).trans
        (Eq.trans ?_ (restrict_app _ _ _ _ _ u₁).symm)
      exact restrict_app_congr (by simp) (by ext i; fin_cases i; rfl) _
    have hb' := (isInvertible_congr_of_π₀_mk_eq hH.1.1
      (congrArg (SSet.mapπ₀ ((horizontal C r).δ 1)) hwb)).2 hb
    have := isInvertible_top hC hcart hH
      ((levMap C r (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋1⦌)).app (op ⦋0⦌) w) (by
        refine (congrArg (IsInvertible (horizontal C r)) ?_).mp hb'
        exact (levMap_app _ _ _ _ _).trans
          ((levMap_app_congr (by simp) (by simp) _).trans (levMap_app _ _ _ _ _).symm))
    refine (congrArg (IsInvertible (horizontal C r)) ?_).mp this
    exact (levMap_app _ _ _ _ _).trans
      ((levMap_app_congr (by simp) (by simp) _).trans (levMap_app _ _ _ _ _).symm)
  have hmid : SSet.π₀.mk (((horizontal C r).δ 2).app (op ⦋0⦌) T') =
      SSet.π₀.mk (((horizontal C r).δ 0).app (op ⦋0⦌) T) := by
    have := congrArg (SSet.mapπ₀ (levMap C r (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))) hwS
    refine Eq.trans (congrArg SSet.π₀.mk ?_) (this.trans (congrArg SSet.π₀.mk ?_))
    · exact (levMap_app _ _ _ _ _).trans
        ((levMap_app_congr (by simp) (by simp) _).trans (levMap_app _ _ _ _ _).symm)
    · refine (restrict_app _ _ _ _ _ t).trans (Eq.trans ?_ (restrict_app _ _ _ _ _ t).symm)
      exact restrict_app_congr (by simp) (by ext i; fin_cases i; rfl) _
  have hr := isInvertible_of_triangles hH.1 T' T hT'₁ hT₁ hmid
  have hg := isInvertible_δ_two_of_triangle hH.1 T
    ((isInvertible_congr_of_π₀_mk_eq hH.1.1 hmid).1 hr) hT₁
  exact (isInvertible_congr_of_π₀_mk_eq hH.1.1 (congrArg (SSet.mapπ₀ (horEdge C r)) ht₂)).1
    ((congrArg (IsInvertible (horizontal C r)) hT₂).mpr hg)

include hC hcart hV hL in
/-- The vertical side of an invertible arrow is invertible. -/
theorem isInvertible_verEdge {e : ((total C r) _⦋1⦌) _⦋0⦌} (he : IsInvertible (total C r) e) :
    IsInvertible (vertical C r) ((verEdge C r).app (op ⦋0⦌) e) := by
  have hK := fun a b ↦ kanComplex_level (r := r) hC (op (pairIndex a b))
  have := hK ⦋0⦌ ⦋0⦌; have := hK ⦋0⦌ ⦋1⦌; have := hK ⦋1⦌ ⦋0⦌; have := hK ⦋0⦌ ⦋2⦌
  have := hL.1 1
  obtain ⟨t, ht₀, ht₁⟩ := (exists_triangles_of_isInvertible he).2
  have i₀ := (isInvertible_congr_of_π₀_mk_eq hL.1 ht₀).2 he
  have i₁ := (isInvertible_congr_of_π₀_mk_eq hL.1 ht₁).2 (isInvertible_degenerate _ _)
  have i₂ := isInvertible_δ_two_of_triangle hL t i₀ i₁
  obtain ⟨u₀, hu₀, hu₁⟩ := (exists_triangles_of_isInvertible i₂).2
  have := hL.1 2
  have := fibration_total_δ (r := r) hC (0 : Fin 3)
  obtain ⟨u₁, hu₁'⟩ : ∃ u' : ((total C r) _⦋2⦌) _⦋0⦌,
      ((total C r).δ 0).app (op ⦋0⦌) u' = ((total C r).δ 2).app (op ⦋0⦌) t ∧
      IsInvertible (vertical C r)
        ((verEdge C r).app (op ⦋0⦌) (((total C r).δ 1).app (op ⦋0⦌) u')) := by
    obtain ⟨u', hu', hu''⟩ := exists_app_eq_π₀_mk_eq ((total C r).δ 0) u₀ _ hu₀
    exact ⟨u', hu', (isInvertible_congr_of_π₀_mk_eq hV.1.1 (congrArg (SSet.mapπ₀ (verEdge C r))
      ((congrArg (SSet.mapπ₀ ((total C r).δ 1)) hu'').trans hu₁))).2 (isInvertible_verEdge_σ _)⟩
  let T := (restrict C r (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) (𝟙 ⦋2⦌) (isBelow_const_last _ _)).app
    (op ⦋0⦌) t
  have hT₁ : IsInvertible (vertical C r) (((vertical C r).δ 1).app (op ⦋0⦌) T) := by
    refine (congrArg (IsInvertible (vertical C r)) ?_).mp
      ((isInvertible_congr_of_π₀_mk_eq hV.1.1 (congrArg (SSet.mapπ₀ (verEdge C r)) ht₁)).2
        (isInvertible_verEdge_σ _))
    refine (restrict_map_app (SimplexCategory.δ (1 : Fin 3)) _ _ _ t).trans
      (Eq.trans ?_ (restrict_app _ _ _ (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 3)) t).symm)
    exact restrict_app_congr (by ext i; fin_cases i; rfl) (by simp) _
  have hT₀ : (verEdge C r).app (op ⦋0⦌) (((total C r).δ 0).app (op ⦋0⦌) t) =
      ((vertical C r).δ 0).app (op ⦋0⦌) T := by
    refine (restrict_map_app (SimplexCategory.δ (0 : Fin 3)) _ _ _ t).trans
      (Eq.trans ?_ (restrict_app _ _ _ (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 3)) t).symm)
    exact restrict_app_congr (by ext i; fin_cases i; rfl) (by simp) _
  let left := (restrict C r (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) (𝟙 ⦋2⦌)
    (isBelow_const_last _ _)).app (op ⦋0⦌) u₁
  let bottom := (restrict C r (SimplexCategory.δ (0 : Fin 3)) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)
    (by intro x y; fin_cases x; fin_cases y <;> decide)).app (op ⦋0⦌) t
  let S := (restrict C r (SimplexCategory.δ (0 : Fin 3)) (SimplexCategory.δ (2 : Fin 3))
    (by intro x y; fin_cases x <;> fin_cases y <;> decide)).app (op ⦋0⦌) t
  have hlb : (levMap C r (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋2⦌ (Fin.last 2))).app (op ⦋0⦌) left =
      (levMap C r (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋0⦌)).app (op ⦋0⦌) bottom := by
    have key := congrArg (fun z ↦ (restrict C r (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (fun _ _ ↦ le_rfl)).app (op ⦋0⦌) z) hu₁'.1
    refine (restrict_app _ _ _ _ _ u₁).trans (Eq.trans ?_ (restrict_app _ _ _ _ _ t).symm)
    refine Eq.trans ?_ (((restrict_map_app _ _ _ _ u₁).symm.trans
      (key.trans (restrict_map_app _ _ _ _ t))).trans (restrict_app_congr ?_ ?_ _))
    · exact restrict_app_congr (by ext i; fin_cases i; rfl) (by ext i; fin_cases i; rfl) _
    · ext i; fin_cases i; rfl
    · ext i; fin_cases i; rfl
  obtain ⟨w, hwl, hwb, hwS⟩ := exists_filler_of_square (isHomotopyPullback_level hcart 1 2)
    (isHomotopyPullback_level hcart 1 1)
    (levMap C r (𝟙 ⦋1⦌) (SimplexCategory.δ (0 : Fin 3)))
    (levMap C r (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 3))) (𝟙 _) (𝟙 _)
    (by rw [levMap_comp, levMap_comp]; congr 1)
    (by rw [Category.comp_id, levMap_comp]; congr 1)
    (by rw [Category.comp_id, levMap_comp]; congr 1)
    (by rw [Category.comp_id, Category.id_comp])
    hlb (s := S)
    (by
      refine (restrict_app _ _ _ _ _ t).trans
        (Eq.trans ?_ (restrict_app _ _ _ _ _ u₁).symm)
      have key := congrArg (fun z ↦ (verEdge C r).app (op ⦋0⦌) z) hu₁'.1
      refine Eq.trans ?_ (((restrict_map_app _ _ _ _ t).symm.trans
        (key.symm.trans (restrict_map_app _ _ _ _ u₁))).trans
        (restrict_app_congr (by ext i; fin_cases i; rfl) (by simp) _))
      exact restrict_app_congr (by ext i; fin_cases i; rfl) (by simp) _)
    (by
      refine (restrict_app _ _ _ _ _ t).trans (restrict_app_congr ?_ ?_ _)
      · simp
      · ext i; fin_cases i; rfl)
  let T' := (levMap C r (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋2⦌)).app (op ⦋0⦌) w
  have hT'₁ : IsInvertible (vertical C r) (((vertical C r).δ 1).app (op ⦋0⦌) T') := by
    have hl : IsInvertible (vertical C r) (((vertical C r).δ 1).app (op ⦋0⦌) left) := by
      refine (congrArg (IsInvertible (vertical C r)) ?_).mp hu₁'.2
      refine (restrict_map_app _ _ _ _ u₁).trans
        (Eq.trans ?_ (restrict_app _ _ _ _ _ u₁).symm)
      exact restrict_app_congr (by ext i; fin_cases i; rfl) (by simp) _
    have hl' := (isInvertible_congr_of_π₀_mk_eq hV.1.1
      (congrArg (SSet.mapπ₀ ((vertical C r).δ 1)) hwl)).2 hl
    have := isInvertible_right hC hcart hV
      ((levMap C r (𝟙 ⦋1⦌) (SimplexCategory.δ (1 : Fin 3))).app (op ⦋0⦌) w) (by
        refine (congrArg (IsInvertible (vertical C r)) ?_).mp hl'
        exact (levMap_app _ _ _ _ _).trans
          ((levMap_app_congr (by simp) (by simp) _).trans (levMap_app _ _ _ _ _).symm))
    refine (congrArg (IsInvertible (vertical C r)) ?_).mp this
    exact (levMap_app _ _ _ _ _).trans
      ((levMap_app_congr (by simp) (by simp) _).trans (levMap_app _ _ _ _ _).symm)
  have hmid : SSet.π₀.mk (((vertical C r).δ 0).app (op ⦋0⦌) T') =
      SSet.π₀.mk (((vertical C r).δ 2).app (op ⦋0⦌) T) := by
    have := congrArg (SSet.mapπ₀ (levMap C r (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋1⦌))) hwS
    refine Eq.trans (congrArg SSet.π₀.mk ?_) (this.trans (congrArg SSet.π₀.mk ?_))
    · exact (levMap_app _ _ _ _ _).trans
        ((levMap_app_congr (by simp) (by simp) _).trans (levMap_app _ _ _ _ _).symm)
    · refine (restrict_app _ _ _ _ _ t).trans (Eq.trans ?_ (restrict_app _ _ _ _ _ t).symm)
      exact restrict_app_congr (by ext i; fin_cases i; rfl) (by simp) _
  have hr := isInvertible_of_triangles hV.1 T T' hT₁ hT'₁ hmid.symm
  have hg := isInvertible_δ_zero_of_triangle hV.1 T hr hT₁
  exact (isInvertible_congr_of_π₀_mk_eq hV.1.1 (congrArg (SSet.mapπ₀ (verEdge C r)) ht₀)).1
    ((congrArg (IsInvertible (vertical C r)) hT₀).mpr hg)

end FusionFieldTheory.Codiagonal
