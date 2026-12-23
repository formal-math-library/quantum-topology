import Canon.CobordismLurie.AnyUniverse.Proofs.Small.Constructions

/-!
# All homotopy fibres of a natural map as one construction

The homotopy fibres of a natural map of constructions of spaces over all simplices of its target
form one construction, in which each fibre over a point sits.  So points of fibres come from
countable diagrams.

## Main definitions

* `CobordismLurie.AnyUniverse.fibres η`, with the inclusions `CobordismLurie.AnyUniverse.toFibres`.

## Main results

* `CobordismLurie.AnyUniverse.exists_preimage_fibre`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat

noncomputable section

namespace CobordismLurie.AnyUniverse

variable {D : Type} [SmallCategory D]

section Fibres

variable {A Z : (D ⥤ SSet.{u}) ⥤ SSet.{u}} (η : A ⟶ Z)
  {X : (D ⥤ SSet.{u})} {z : (Δ[0] : SSet.{u}) ⟶ Z.obj X} {K : SSet.{u}}

/-- The homotopy fibres of a natural map over all simplices of its target, as one construction. -/
abbrev fibres : (D ⥤ SSet.{u}) ⥤ SSet.{u} :=
  hoPullbackFunctor η (𝟙 Z)

/-- The simplex of the source of a simplex of the homotopy fibres. -/
def fibresTotal (X : (D ⥤ SSet.{u})) : (fibres η).obj X ⟶ A.obj X :=
  hoPullback.fst (η.app X) ((𝟙 Z : Z ⟶ Z).app X)

/-- The simplex under a simplex of the homotopy fibres. -/
def fibresBase (X : (D ⥤ SSet.{u})) : (fibres η).obj X ⟶ Z.obj X :=
  hoPullback.snd (η.app X) ((𝟙 Z : Z ⟶ Z).app X)

/-- The path of a simplex of the homotopy fibres. -/
def fibresPath (X : (D ⥤ SSet.{u})) : (fibres η).obj X ⟶ pathSpace (Z.obj X) :=
  hoPullback.path (η.app X) ((𝟙 Z : Z ⟶ Z).app X)

/-- Maps into all homotopy fibres agree when their three components agree. -/
theorem fibres_hom_ext {s t : K ⟶ (fibres η).obj X}
    (h₁ : s ≫ fibresTotal η X = t ≫ fibresTotal η X)
    (h₂ : s ≫ fibresBase η X = t ≫ fibresBase η X)
    (h₃ : s ≫ fibresPath η X = t ≫ fibresPath η X) : s = t :=
  hoPullback.hom_ext h₁ h₂ h₃

/-- The base of a simplex of the homotopy fibres is natural. -/
theorem map_fibresBase {X' : (D ⥤ SSet.{u})} (f : X ⟶ X') :
    (fibres η).map f ≫ fibresBase η X' = fibresBase η X ≫ Z.map f := by
  dsimp only [fibresBase, fibres, hoPullbackFunctor]
  exact hoPullback.map_snd ..

/-- The homotopy fibre over a point, inside all homotopy fibres. -/
def toFibres (z : (Δ[0] : SSet.{u}) ⟶ Z.obj X) :
    hoPullback (η.app X) z ⟶ (fibres η).obj X :=
  hoPullback.map (f' := η.app X) (g' := (𝟙 Z : Z ⟶ Z).app X) (𝟙 _) z (𝟙 _) (by simp) (by simp)

/-- The inclusion of a fibre keeps the simplex of the source. -/
@[reassoc]
theorem toFibres_total : toFibres η z ≫ fibresTotal η X = hoPullback.fst (η.app X) z :=
  (hoPullback.map_fst ..).trans (Category.comp_id _)

/-- A fibre lies over its point. -/
@[reassoc]
theorem toFibres_base : toFibres η z ≫ fibresBase η X = hoPullback.snd (η.app X) z ≫ z :=
  hoPullback.map_snd ..

/-- The inclusion of a fibre keeps the path. -/
@[reassoc]
theorem toFibres_path : toFibres η z ≫ fibresPath η X = hoPullback.path (η.app X) z :=
  (hoPullback.map_path ..).trans
    (by rw [CategoryTheory.Functor.map_id, Category.comp_id])

/-- The base of a point of one homotopy fibre is the point of that fibre. -/
theorem comp_toFibres_base (p : K ⟶ hoPullback (η.app X) z) :
    (p ≫ toFibres η z) ≫ fibresBase η X = (p ≫ hoPullback.snd _ _) ≫ z := by
  rw [Category.assoc, toFibres_base, Category.assoc]

/-- A simplex of the homotopy fibres over a point is determined among all fibres. -/
theorem toFibres_cancel {p q : K ⟶ hoPullback (η.app X) z}
    (h : p ≫ toFibres η z = q ≫ toFibres η z) : p = q := by
  refine hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  · rw [← toFibres_total, reassoc_of% h]
  · rw [← toFibres_path, reassoc_of% h]

/-- A map into all homotopy fibres lying over a point, as a map into the fibre over it. -/
def ofFibres (s : K ⟶ (fibres η).obj X) (b : K ⟶ (Δ[0] : SSet.{u}))
    (h : s ≫ fibresBase η X = b ≫ z) : K ⟶ hoPullback (η.app X) z :=
  hoPullback.mk (s ≫ fibresTotal η X) b (s ≫ fibresPath η X)
    ((Category.assoc _ _ _).trans ((congrArg (s ≫ ·) (hoPullback.condition₀ _ _)).trans
      (Category.assoc _ _ _).symm))
    (h.symm.trans ((congrArg (s ≫ ·) ((Category.comp_id _).symm.trans
      (hoPullback.condition₁ (η.app X) ((𝟙 Z : Z ⟶ Z).app X)))).trans
      (Category.assoc _ _ _).symm))

/-- The map into the fibre over a point gives back the map into all fibres. -/
theorem ofFibres_comp (s : K ⟶ (fibres η).obj X) (b : K ⟶ (Δ[0] : SSet.{u}))
    (h : s ≫ fibresBase η X = b ≫ z) : ofFibres η s b h ≫ toFibres η z = s := by
  refine fibres_hom_ext η ?_ ?_ ?_
  · rw [Category.assoc, toFibres_total, ofFibres, hoPullback.mk_fst]
  · rw [Category.assoc, toFibres_base, ofFibres, hoPullback.mk_snd_assoc, h]
  · rw [Category.assoc, toFibres_path, ofFibres, hoPullback.mk_path]

/-- The inclusions of the homotopy fibres are natural. -/
theorem map_comp_toFibres {X' : (D ⥤ SSet.{u})} (f : X ⟶ X')
    {z' : (Δ[0] : SSet.{u}) ⟶ Z.obj X'} (hf : η.app X ≫ Z.map f = A.map f ≫ η.app X')
    (hg : z ≫ Z.map f = 𝟙 _ ≫ z') :
    hoPullback.map (A.map f) (𝟙 _) (Z.map f) hf hg ≫ toFibres η z' =
      toFibres η z ≫ (fibres η).map f := by
  have h₁ : (fibres η).map f ≫ fibresTotal η X' = fibresTotal η X ≫ A.map f := by
    dsimp only [fibresTotal, fibres, hoPullbackFunctor]
    exact hoPullback.map_fst ..
  have h₃ : (fibres η).map f ≫ fibresPath η X' =
      fibresPath η X ≫ (ihom (Δ[1] : SSet.{u})).map (Z.map f) := by
    dsimp only [fibresPath, fibres, hoPullbackFunctor]
    exact hoPullback.map_path ..
  refine fibres_hom_ext η ?_ ?_ ?_
  · rw [Category.assoc, toFibres_total, hoPullback.map_fst, Category.assoc, h₁,
      toFibres_total_assoc]
  · rw [Category.assoc, toFibres_base, hoPullback.map_snd_assoc, Category.assoc,
      map_fibresBase, toFibres_base_assoc, hg]
  · rw [Category.assoc, toFibres_path, hoPullback.map_path, Category.assoc, h₃,
      toFibres_path_assoc]

/-- A point of a homotopy fibre comes from one on a countable diagram. -/
theorem exists_preimage_fibre (hA : IsCountablySupportedSpace A) (hZ : IsCountablySupportedSpace Z)
    (p : (Δ[0] : SSet.{u}) ⟶ hoPullback (η.app X) z) :
    ∃ (W : (D ⥤ SSet.{u})) (f : W ⟶ X) (z' : (Δ[0] : SSet.{u}) ⟶ Z.obj W)
      (hg : z' ≫ Z.map f = 𝟙 _ ≫ z) (p' : (Δ[0] : SSet.{u}) ⟶ hoPullback (η.app W) z'),
      IsCountableDiagram W ∧
        p' ≫ hoPullback.map (A.map f) (𝟙 _) (Z.map f) (η.naturality f).symm hg = p := by
  have hT : IsCountablySupportedSpace (fibres η) := .hoPullback _ _ hA hZ hZ
  obtain ⟨W, f, s, hW, hs⟩ := (hT.hom (Δ[0] : SSet.{u})
    (countable_stdSimplex_obj ⦋0⦌)).exists_preimage X (p ≫ toFibres η z)
  change s ≫ (fibres η).map f = p ≫ toFibres η z at hs
  have hg : (s ≫ fibresBase η W) ≫ Z.map f = 𝟙 _ ≫ z := by
    rw [Category.assoc, ← map_fibresBase, ← Category.assoc, hs, comp_toFibres_base,
      SSet.stdSimplex.isTerminalObj₀.hom_ext (p ≫ _) (𝟙 _)]
  refine ⟨W, f, _, hg, ofFibres η s (𝟙 _) (Category.id_comp _).symm, hW, toFibres_cancel η ?_⟩
  rw [Category.assoc, map_comp_toFibres, ← Category.assoc, ofFibres_comp, hs]

end Fibres

/-- Three points of a simplicial set determine, and are determined by, the map they give. -/
theorem lift_const₃_ext {K : SSet.{u}} {x y z x' y' z' : K _⦋0⦌}
    (h : (lift (SSet.const x) (lift (SSet.const y) (SSet.const z)) :
        (Δ[0] : SSet.{u}) ⟶ K ⊗ (K ⊗ K)) =
      lift (SSet.const x') (lift (SSet.const y') (SSet.const z'))) :
    x = x' ∧ y = y' ∧ z = z' := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [SSet.yonedaEquiv_const] using congrArg (fun q ↦ SSet.yonedaEquiv (q ≫ fst _ _)) h
  · simpa [SSet.yonedaEquiv_const] using
      congrArg (fun q ↦ SSet.yonedaEquiv (q ≫ snd _ _ ≫ fst _ _)) h
  · simpa [SSet.yonedaEquiv_const] using
      congrArg (fun q ↦ SSet.yonedaEquiv (q ≫ snd _ _ ≫ snd _ _)) h

/-- The image of a triple of points. -/
theorem lift_const₃_map {K K' : SSet.{u}} (φ : K ⟶ K') (x y z : K _⦋0⦌) :
    (lift (SSet.const x) (lift (SSet.const y) (SSet.const z)) :
        (Δ[0] : SSet.{u}) ⟶ K ⊗ (K ⊗ K)) ≫ (φ ⊗ₘ (φ ⊗ₘ φ)) =
      lift (SSet.const (φ.app _ x)) (lift (SSet.const (φ.app _ y)) (SSet.const (φ.app _ z))) := by
  ext : 1
  · simp [SSet.const_comp]
  · ext : 1 <;> simp [SSet.const_comp]

end CobordismLurie.AnyUniverse

end
