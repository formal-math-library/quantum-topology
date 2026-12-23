import Canon.AlgebraicTopology.Spectrum.Thom.RLine

universe u v w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  AugmentedSimplexCategory SSet

noncomputable section

namespace SSet.RLineSanity

/-- A simplicial operator `[0] ⟶ [0]` acts as the identity on vertices. -/
theorem map_zero_self (C : SSet.{w}) (f : Opposite.op ⦋0⦌ ⟶ Opposite.op ⦋0⦌) (x : C _⦋0⦌) :
    C.map f x = x := by
  rw [show f = 𝟙 _ from Quiver.Hom.unop_inj (Subsingleton.elim _ _), Functor.map_id_apply]

/-- The cone-point inclusion `[0] ⟶ [0] ⋆ [0] = [1]` is the face `δ 0` (vertex `1`). -/
theorem inr'_zero_zero : (inr' ⦋0⦌ ⦋0⦌ : ⦋0⦌ ⟶ ⦋1⦌) = SimplexCategory.δ 0 := by
  ext i : 3
  fin_cases i
  rw [inr'_eval]
  rfl

/-- The base inclusion `[0] ⟶ [0] ⋆ [0] = [1]` is the face `δ 1` (vertex `0`). -/
theorem inl'_zero_zero : (inl' ⦋0⦌ ⦋0⦌ : ⦋0⦌ ⟶ ⦋1⦌) = SimplexCategory.δ 1 := by
  ext i : 3
  fin_cases i
  rw [inl'_eval]
  rfl

/-- The identity `c ⟶ c` (the degenerate edge) as a vertex of the slice `C_{/c}`. -/
def overSliceId (C : SSet.{w}) (c : C _⦋0⦌) : (C.overSlice c : SSet.{w}) _⦋0⦌ :=
  ⟨(C.σ 0 c : C _⦋1⦌), by
    have e : C.map (inr' ⦋0⦌ ⦋0⦌).op (C.map (SimplexCategory.σ 0).op c) = c :=
      (C.map_comp_apply (SimplexCategory.σ 0).op (inr' ⦋0⦌ ⦋0⦌).op c).symm.trans
        (map_zero_self C _ c)
    exact e⟩

/-- The identity vertex of `C_{/c}` lies over `c`. -/
theorem overSliceProj_overSliceId (C : SSet.{w}) (c : C _⦋0⦌) :
    (overSliceProj C c).app _ (overSliceId C c) = c :=
  (C.map_comp_apply (SimplexCategory.σ 0).op (inl' ⦋0⦌ ⦋0⦌).op c).symm.trans (map_zero_self C _ c)

/-- A map `f : C ⟶ D` with `f c = d` induces `C_{/c} ⟶ D_{/d}`. -/
def overSliceMap {C D : SSet.{w}} (f : C ⟶ D) {c : C _⦋0⦌} {d : D _⦋0⦌} (h : f.app _ c = d) :
    (C.overSlice c : SSet.{w}) ⟶ D.overSlice d where
  app n := TypeCat.ofHom fun σ ↦ ⟨f.app _ σ.1, by
    have hσ : C.map (inr' n.unop ⦋0⦌).op σ.1 = c := σ.2
    exact (NatTrans.naturality_apply f (inr' n.unop ⦋0⦌).op σ.1).symm.trans
      ((congrArg (f.app _) hσ).trans h)⟩
  naturality n m θ := by
    ext σ
    apply Subtype.ext
    exact NatTrans.naturality_apply f (SimplexCategory.joinZero.map θ.unop).op σ.1

/-- An isomorphism `e : C ≅ D` with `e c = d` induces `C_{/c} ≅ D_{/d}`. -/
def overSliceIso {C D : SSet.{w}} (e : C ≅ D) {c : C _⦋0⦌} {d : D _⦋0⦌} (h : e.hom.app _ c = d) :
    (C.overSlice c : SSet.{w}) ≅ D.overSlice d where
  hom := overSliceMap e.hom h
  inv := overSliceMap e.inv (by rw [← h]; exact congrArg (fun g : C ⟶ C => g.app _ c) e.hom_inv_id)
  hom_inv_id := by
    ext n σ
    apply Subtype.ext
    exact congrArg (fun g : C ⟶ C => g.app (Opposite.op (SimplexCategory.joinZero.obj n.unop)) σ.1)
      e.hom_inv_id
  inv_hom_id := by
    ext n σ
    apply Subtype.ext
    exact congrArg (fun g : D ⟶ D => g.app (Opposite.op (SimplexCategory.joinZero.obj n.unop)) σ.1)
      e.inv_hom_id

/-- Any two maps into `(Δ⁰)^op` agree (it is terminal). -/
theorem op_point_hom_ext {Z : SSet.{w}} (a b : Z ⟶ (Δ[0] : SSet.{w}).op) : a = b := by
  ext n z
  exact opObjEquiv.injective (stdSimplex.objEquiv.injective (Subsingleton.elim _ _))

/-- The vertex of `(Δ⁰)^op`. -/
def opPoint : (Δ[0] : SSet.{w}).op _⦋0⦌ := opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 0)

/-- The constant-diagram map `D ⟶ Fun((Δ⁰)^op, D)` is an isomorphism, with inverse the
evaluation at the point. -/
def constIso (D : SSet.{w}) : D ≅ (ihom (Δ[0] : SSet.{w}).op).obj D where
  hom := curry (snd _ D)
  inv := evalAt D opPoint
  hom_inv_id := by
    unfold evalAt
    rw [← Category.assoc, comp_lift, comp_const, Category.comp_id, ← Category.id_comp (curry _),
      ← lift_whiskerLeft, Category.assoc, whiskerLeft_curry_ihom_ev_app]
    simp only [lift_snd]
  inv_hom_id := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, whiskerLeft_snd, uncurry_id_eq_ev]
    unfold evalAt
    rw [← Category.assoc, comp_lift, comp_const, Category.comp_id,
      show lift (const opPoint) (snd (Δ[0] : SSet.{w}).op ((ihom (Δ[0] : SSet.{w}).op).obj D)) =
        𝟙 _ from CartesianMonoidalCategory.hom_ext _ _ (op_point_hom_ext _ _) (by simp),
      Category.id_comp]

/-- The degenerate edge of a vertex is an equivalence. -/
theorem isEquivalenceEdge_id (Y : SSet.{w}) (y : Y _⦋0⦌) :
    IsEquivalenceEdge (Edge.id y).edge := by
  unfold IsEquivalenceEdge
  have key : ∀ {A B : Arrow (Truncated.HomotopyCategory ((truncation 2).obj Y))},
      A = B → IsIso B.hom → IsIso A.hom := by
    rintro _ _ rfl h; exact h
  refine key (Truncated.HomotopyCategory.congr_arrowMk_homMk
    (Edge.mk' (Edge.id y).edge).toTruncated
    (Truncated.Edge.id (X := (truncation 2).obj Y) y) rfl) ?_
  dsimp only [Arrow.mk_hom]
  erw [Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj Y) y]
  exact IsIso.id _

end SSet.RLineSanity

namespace CoordinateFree.LSmashStructure.SAlgebra.RLineSanity

open ModInfinityCategory SSet.RLineSanity

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {𝕃 : Monad (Spectrum.{u, v} (IndexingSet.univ : IndexingSet U))} {L : LSmashStructure 𝕃}
  {R : L.SAlgebra} (𝓜 : R.ModInfinityCategory)

/-- The constant functor at `R` is a bundle of `R`-modules over any `X`, with fibre `R`.
Catalogue: ht-def-bundle-of-r-modules-over-a-space. -/
theorem const_unit_fiber (X : SSet) (x : X _⦋0⦌) :
    Bundle.fiber (SSet.const 𝓜.unit : 𝓜.Bundle X) x = 𝓜.unit :=
  map_zero_self 𝓜.carrier _ 𝓜.unit

/-- Contravariance: the transport of a bundle along a path `e : x ⟶ y` starts at the fibre over
`y`, the target of `e`.
Catalogue: ht-def-bundle-of-r-modules-over-a-space. -/
theorem transport_source {X : SSet} (f : 𝓜.Bundle X) (e : X _⦋1⦌) :
    𝓜.carrier.δ 1 (f.transport e) = f.fiber (X.δ 0 e) := by
  rw [Bundle.transport, Bundle.fiber, ← δ_naturality_apply, op_δ]
  rfl

/-- The constant functor at `R` is a bundle of `R`-lines, lying over the constant bundle
of `R`-modules at `R`.
Catalogue: ht-def-bundle-of-r-lines-over-a-space. -/
theorem const_unitLine_toBundle (X : SSet) :
    LineBundle.toBundle (SSet.const 𝓜.unitLine : 𝓜.LineBundle X) = SSet.const 𝓜.unit :=
  SSet.const_comp (X := X.op) 𝓜.unitLine (Subcomplex.ι 𝓜.lines)

/-- Every fibre of a bundle of `R`-lines is an `R`-line.
Catalogue: ht-def-bundle-of-r-lines-over-a-space. -/
theorem lineBundle_fiber_isLine {X : SSet} (f : 𝓜.LineBundle X) (x : X _⦋0⦌) :
    𝓜.IsLine (Bundle.fiber (LineBundle.toBundle f) x) := by
  have h := (f.app _ (opObjEquiv.symm x)).2.1 (𝟙 _)
  rw [op_id, Functor.map_id_apply] at h
  exact h

/-- Every transport of a bundle of `R`-lines is an equivalence (`R`-line is an ∞-groupoid: its
edges are equivalences of `R`-modules, not arbitrary maps of `R`-modules).
Catalogue: ht-def-bundle-of-r-lines-over-a-space. -/
theorem lineBundle_transport_isEquivalence {X : SSet} (f : 𝓜.LineBundle X) (e : X _⦋1⦌) :
    IsEquivalenceEdge (Bundle.transport (LineBundle.toBundle f) e) := by
  have h := (f.app _ (opObjEquiv.symm e)).2.2 (𝟙 _)
  rw [op_id, Functor.map_id_apply] at h
  exact h

/-- The inclusion `RX-line ⟶ RX-mod` is pointwise the inclusion `R-line ⟶ R-mod`: evaluating at
`x` commutes with it.
Catalogue: ht-def-categories-of-r-modules-and-r-lines-over-a-space-the-trivial. -/
theorem lineBundlesι_evalAt (X : SSet) (x : X.op _⦋0⦌) :
    𝓜.lineBundlesι X ≫ evalAt 𝓜.carrier x = evalAt (𝓜.lines : SSet) x ≫ 𝓜.lines.ι := by
  unfold lineBundlesι evalAt
  rw [Category.assoc, ← ihom.ev_naturality, ← Category.assoc (lift _ _), lift_whiskerLeft,
    Category.id_comp, ← Category.assoc, comp_lift, comp_const, Category.comp_id]

/-- `RX` is a distinguished object of `RX-line`, the constant functor with value `R`: as
an `RX`-module its value at every point is `R`.
Catalogue: ht-def-categories-of-r-modules-and-r-lines-over-a-space-the-trivial. -/
theorem trivialBundle_eval (X : SSet) (x : X.op _⦋0⦌) :
    (𝓜.lineBundlesι X ≫ evalAt 𝓜.carrier x).app _ (𝓜.trivialBundle X) = 𝓜.unit := by
  have h : curry (snd X.op (𝓜.lines : SSet)) ≫ evalAt (𝓜.lines : SSet) x = 𝟙 _ := by
    unfold evalAt
    rw [← Category.assoc, comp_lift, comp_const, Category.comp_id, ← Category.id_comp (curry _),
      ← lift_whiskerLeft, Category.assoc, whiskerLeft_curry_ihom_ev_app]
    simp only [lift_snd]
  rw [lineBundlesι_evalAt]
  exact congrArg (fun g => (g ≫ Subcomplex.ι 𝓜.lines).app (Opposite.op ⦋0⦌) 𝓜.unitLine) h

/-- Every value of an object of `RX-line`, read in `RX-mod`, is an `R`-line.
Catalogue: ht-def-categories-of-r-modules-and-r-lines-over-a-space-the-trivial. -/
theorem lineBundles_eval_isLine (X : SSet) (F : (𝓜.lineBundles X) _⦋0⦌) (x : X.op _⦋0⦌) :
    𝓜.IsLine ((𝓜.lineBundlesι X ≫ evalAt 𝓜.carrier x).app _ F) := by
  rw [lineBundlesι_evalAt]
  have h := ((evalAt (𝓜.lines : SSet) x).app _ F).2.1 (𝟙 _)
  rw [op_id, Functor.map_id_apply] at h
  exact h

/-- `R` with the identity equivalence `R ≃ R` is an object of `R-triv` lying over
`R ∈ R-line`.
Catalogue: ht-def-r-triv-the-category-of-trivialized-r-lines. -/
theorem trivializedLines_id : ∃ v : 𝓜.trivializedLines _⦋0⦌,
    𝓜.trivializedLinesForget.app _ v = 𝓜.unitLine ∧
      (v.1 : (𝓜.lines : SSet) _⦋1⦌) = (𝓜.lines : SSet).σ 0 𝓜.unitLine :=
  ⟨overSliceId _ _, overSliceProj_overSliceId _ _, rfl⟩

/-- Every object of `R-triv` is an edge `L ⟶ R` of `R`-line (an equivalence), with `L` its image
under the forgetful map `R-triv ⟶ R-line`.
Catalogue: ht-def-r-triv-the-category-of-trivialized-r-lines. -/
theorem trivializedLines_vertex (v : 𝓜.trivializedLines _⦋0⦌) :
    (𝓜.lines : SSet).δ 0 (v.1 : (𝓜.lines : SSet) _⦋1⦌) = 𝓜.unitLine ∧
      (𝓜.lines : SSet).δ 1 (v.1 : (𝓜.lines : SSet) _⦋1⦌) = 𝓜.trivializedLinesForget.app _ v := by
  have hv : (𝓜.lines : SSet).map (inr' ⦋0⦌ ⦋0⦌).op v.1 = 𝓜.unitLine := v.2
  exact ⟨(congrArg (fun g : ⦋0⦌ ⟶ ⦋1⦌ => (𝓜.lines : SSet).map g.op (v.1 : (𝓜.lines : SSet) _⦋1⦌))
      inr'_zero_zero.symm).trans hv,
    congrArg (fun g : ⦋0⦌ ⟶ ⦋1⦌ => (𝓜.lines : SSet).map g.op (v.1 : (𝓜.lines : SSet) _⦋1⦌))
      inl'_zero_zero.symm⟩

/-- A trivialization `L ⟶ RX` makes `L` isomorphic to `RX` in the homotopy category of `RX`-mod.
Catalogue: ht-def-trivialization-of-an-rx-module-and-rx-triv. -/
theorem trivialization_nonempty_iso {X : SSet} {Lb : (𝓜.bundles X) _⦋0⦌}
    (t : 𝓜.Trivialization X Lb) :
    Nonempty (hoObj Lb ≅ hoObj ((𝓜.lineBundlesι X).app _ (𝓜.trivialBundle X))) :=
  ⟨eqToIso (congrArg hoObj t.edge.src_eq.symm) ≪≫
    @asIso _ _ _ _ (Truncated.HomotopyCategory.homMk (Edge.mk' t.edge.edge).toTruncated)
      t.isEquivalence ≪≫ eqToIso (congrArg hoObj t.edge.tgt_eq)⟩

/-- `RX` is trivialized by its identity.
Catalogue: ht-def-trivialization-of-an-rx-module-and-rx-triv. -/
theorem trivialBundle_trivialization (X : SSet) :
    Nonempty (𝓜.Trivialization X ((𝓜.lineBundlesι X).app _ (𝓜.trivialBundle X))) :=
  ⟨⟨Edge.id _, isEquivalenceEdge_id _ _⟩⟩

/-- Every object of `RX-triv` is an edge `L ⟶ RX` of `RX-line`, with `L = ι_X` of it.
Catalogue: ht-def-trivialization-of-an-rx-module-and-rx-triv. -/
theorem trivializedLineBundles_vertex (X : SSet) (v : (𝓜.trivializedLineBundles X) _⦋0⦌) :
    (𝓜.lineBundles X).δ 0 (v.1 : (𝓜.lineBundles X) _⦋1⦌) = 𝓜.trivialBundle X ∧
      (𝓜.lineBundles X).δ 1 (v.1 : (𝓜.lineBundles X) _⦋1⦌) =
        (𝓜.trivializedLineBundlesProj X).app _ v := by
  have hv : (𝓜.lineBundles X).map (inr' ⦋0⦌ ⦋0⦌).op v.1 = 𝓜.trivialBundle X := v.2
  exact ⟨(congrArg (fun g : ⦋0⦌ ⟶ ⦋1⦌ => (𝓜.lineBundles X).map g.op
      (v.1 : (𝓜.lineBundles X) _⦋1⦌)) inr'_zero_zero.symm).trans hv,
    congrArg (fun g : ⦋0⦌ ⟶ ⦋1⦌ => (𝓜.lineBundles X).map g.op (v.1 : (𝓜.lineBundles X) _⦋1⦌))
      inl'_zero_zero.symm⟩

/-- When `X` is a point, `RX-triv` recovers `R-triv`.
Catalogue: ht-def-trivialization-of-an-rx-module-and-rx-triv. -/
theorem trivializedLineBundles_point :
    Nonempty (𝓜.trivializedLineBundles Δ[0] ≅ 𝓜.trivializedLines) :=
  ⟨(overSliceIso (c := 𝓜.unitLine) (d := 𝓜.trivialBundle Δ[0]) (constIso (𝓜.lines : SSet))
    rfl).symm⟩

end CoordinateFree.LSmashStructure.SAlgebra.RLineSanity
