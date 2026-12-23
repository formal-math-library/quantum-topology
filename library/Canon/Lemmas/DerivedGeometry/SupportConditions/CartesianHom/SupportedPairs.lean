import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.PairSimplices

/-!
# Supported pairs along a diagram of smooth points

Along a diagram `j` of affines smooth over `Y` indexed by `D`, a semifree pair over the algebra at
an object that is coherent with support there gives an object of the fibre of the family of
supported modules, and a map of pairs over the algebras of an arrow gives an edge over it.

## Main definitions

* `DerivedGeometry.Prestack.levelAlgebra j d`: the algebra at an object.
* `DerivedGeometry.Prestack.IsSupportedPair j N d X`: pairs coherent with support there.
* `DerivedGeometry.Prestack.pairVertex`, `DerivedGeometry.Prestack.pairEdge`,
  `DerivedGeometry.Prestack.pairTriangle`: objects, edges and triangles.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {Y : Prestack k} [Algebra ℚ k] {D : Type (u + 1)}
  [Category.{u + 1} D] (j : nerve D ⟶ (smoothPoints Y : SSet.{u + 1})) (N : SupportCondition Y)

/-- The algebra at an object of a diagram of smooth points. -/
noncomputable abbrev levelAlgebra (d : D) : {R : CommDGAlgCat.{u} k // IsSemifree R} :=
  algebraOf ((smoothPoints.algebra Y).app _ (j.app (op ⦋0⦌) (nerveEquiv.symm d)))

/-- A pair is coherent with support at an object of the diagram. -/
def IsSupportedPair (d : D) (X : SemifreePair k) : Prop :=
  IsCoherentWithSupport (levelAlgebra j d) (N (j.app (op ⦋0⦌) (nerveEquiv.symm d)))
    ((SemifreePair.toFamily k).app (op ⦋0⦌) (nerveEquiv.symm X))

variable {j N}

/-- The vertices of a chain. -/
theorem map_const_eq {C : Type*} [Category C] {n : ℕ} (z : (nerve C) _⦋n⦌) (i : ⦋0⦌ ⟶ ⦋n⦌) :
    (nerve C).map i.op z =
      nerveEquiv.symm ((z : ComposableArrows C n).obj (i.toOrderHom 0)) :=
  ComposableArrows.ext₀ rfl

/-- A supported chain of pairs over a chain of the diagram. -/
noncomputable def pairsSimplex {n : ℕ} (z : (nerve D) _⦋n⦌) (x : (nerve (SemifreePair k)) _⦋n⦌)
    (halg : (moduleFamilyToAlgebra k).app _ ((SemifreePair.toFamily k).app _ x) =
      (smoothPoints.algebra Y).app _ (j.app _ z))
    (hv : ∀ i : Fin (n + 1), IsSupportedPair j N ((z : ComposableArrows D n).obj i)
      ((x : ComposableArrows (SemifreePair k) n).obj i)) :
    (supportedModules Y N : SSet.{u + 1}) _⦋n⦌ :=
  supportedSimplex Y N (j.app _ z) ((SemifreePair.toFamily k).app _ x) halg
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (SemifreePair.toFamily_toNFin k) _) x :))
    fun i => by
      have h₁ : (smoothPoints Y : SSet.{u + 1}).map i.op (j.app _ z) =
          j.app (op ⦋0⦌) (nerveEquiv.symm ((z : ComposableArrows D n).obj (i.toOrderHom 0))) :=
        (NatTrans.naturality_apply j i.op z).symm.trans (congrArg (j.app _) (map_const_eq z i))
      have h₂ : (moduleFamily k).map i.op ((SemifreePair.toFamily k).app _ x) =
          (SemifreePair.toFamily k).app (op ⦋0⦌) (nerveEquiv.symm
            ((x : ComposableArrows (SemifreePair k) n).obj (i.toOrderHom 0))) :=
        (NatTrans.naturality_apply (SemifreePair.toFamily k) i.op x).symm.trans
          (congrArg _ (map_const_eq x i))
      have key : ∀ (P : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (m : (moduleFamily k) _⦋0⦌),
          P = j.app (op ⦋0⦌) (nerveEquiv.symm ((z : ComposableArrows D n).obj (i.toOrderHom 0))) →
          m = (SemifreePair.toFamily k).app (op ⦋0⦌)
            (nerveEquiv.symm ((x : ComposableArrows (SemifreePair k) n).obj (i.toOrderHom 0))) →
          IsCoherentWithSupport (algebraOf ((smoothPoints.algebra Y).app _ P)) (N P) m := by
        rintro _ _ rfl rfl
        exact hv (i.toOrderHom 0)
      exact key _ _ h₁ h₂

/-- A supported chain of pairs lies over the chain of the diagram. -/
theorem proj_pairsSimplex {n : ℕ} (z : (nerve D) _⦋n⦌) (x : (nerve (SemifreePair k)) _⦋n⦌)
    (halg hv) : (supportedModulesProj Y N).app _ (pairsSimplex (j := j) (N := N) z x halg hv) =
      j.app _ z :=
  rfl

omit [Algebra ℚ k] in
/-- The algebra of a supported pair. -/
theorem IsSupportedPair.alg_eq {d : D} {X : SemifreePair k} (h : IsSupportedPair j N d X) :
    X.alg = levelAlgebra j d :=
  h.1

variable {d d' d'' : D} {X X' X'' : SemifreePair k}

/-- **The object of a supported pair.** -/
noncomputable def pairVertex (hX : IsSupportedPair j N d X) :
    (fibre (supportedModulesProj Y N) (j.app (op ⦋0⦌) (nerveEquiv.symm d)) : SSet.{u + 1}) _⦋0⦌ :=
  ⟨pairsSimplex (nerveEquiv.symm d) (nerveEquiv.symm X) (by
      have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app
        (SemifreePair.toFamily_toAlgebra k) (op ⦋0⦌)) (nerveEquiv.symm X)
      refine h₁.trans (Eq.trans ?_ (CoherentNerve.eq_vertexOf_obj _).symm)
      exact (CoherentNerve.eq_vertexOf_obj _).trans (congrArg CoherentNerve.vertexOf hX.alg_eq))
      fun i => by
        obtain rfl := Subsingleton.elim (α := Fin 1) i 0
        exact hX,
    (vertex_mem_fibre_iff _ _ _).2 rfl⟩

omit [Algebra ℚ k] in
/-- The faces of supported chains of pairs. -/
theorem δ_pairsSimplex {n : ℕ} (z : (nerve D) _⦋n + 1⦌)
    (x : (nerve (SemifreePair k)) _⦋n + 1⦌) {halg hv} (i : Fin (n + 2)) (z' : (nerve D) _⦋n⦌)
    (x' : (nerve (SemifreePair k)) _⦋n⦌) (hz : (nerve D).δ i z = z')
    (hx : (nerve (SemifreePair k)).δ i x = x') (s : (supportedModules Y N : SSet.{u + 1}) _⦋n⦌)
    (hs₁ : s.1.1.1 = (j.app _ z').1) (hs₂ : s.1.1.2 = (SemifreePair.toFamily k).app _ x') :
    (supportedModules Y N : SSet.{u + 1}).δ i (pairsSimplex (j := j) (N := N) z x halg hv) = s := by
  subst hz hx
  exact Subtype.ext (Subtype.ext (Prod.ext
    ((congrArg Subtype.val (δ_naturality_apply j i z).symm).trans hs₁.symm)
    ((δ_naturality_apply (SemifreePair.toFamily k) i x).symm.trans hs₂.symm)))

/-- **The edge of a map of supported pairs.** -/
noncomputable def pairEdge (hX : IsSupportedPair j N d X) (hX' : IsSupportedPair j N d' X')
    (l : d ⟶ d') (f : X ⟶ X')
    (hf : (algebraEdge (SemifreePair.algMap f)).edge =
      (smoothPoints.algebra Y).app _ (j.app _ (nerve.edgeMk l).edge)) :
    Edge (pairVertex hX).1 (pairVertex hX').1 :=
  Edge.mk (pairsSimplex (nerve.edgeMk l).edge (nerve.edgeMk f).edge
      ((SemifreePair.toAlgebra_edge f).trans hf) (fun i => by
        fin_cases i
        exacts [hX, hX']))
    (δ_pairsSimplex _ _ 1 _ _ (nerve.edgeMk l).src_eq (nerve.edgeMk f).src_eq _
      rfl rfl)
    (δ_pairsSimplex _ _ 0 _ _ (nerve.edgeMk l).tgt_eq (nerve.edgeMk f).tgt_eq _
      rfl rfl)

/-- The edge lies over the arrow. -/
theorem proj_pairEdge (hX : IsSupportedPair j N d X) (hX' : IsSupportedPair j N d' X')
    (l : d ⟶ d') (f : X ⟶ X') (hf) :
    (supportedModulesProj Y N).app _ (pairEdge hX hX' l f hf).edge =
      j.app _ (nerve.edgeMk l).edge :=
  rfl

/-- **The triangle of two maps of supported pairs.** -/
noncomputable def pairTriangle (hX : IsSupportedPair j N d X) (hX' : IsSupportedPair j N d' X')
    (hX'' : IsSupportedPair j N d'' X'') (l : d ⟶ d') (l' : d' ⟶ d'') (l'' : d ⟶ d'')
    (hl : l ≫ l' = l'') (f : X ⟶ X') (f' : X' ⟶ X'') (f'' : X ⟶ X'') (h : f ≫ f' = f'')
    (hf hf' hf'')
    (ht : (moduleFamilyToAlgebra k).app _ ((SemifreePair.toFamily k).app (op ⦋2⦌)
        (ComposableArrows.mk₂ f f')) =
      (smoothPoints.algebra Y).app (op ⦋2⦌) (j.app (op ⦋2⦌)
        ((ComposableArrows.mk₂ l l' :) : (nerve D) _⦋2⦌))) :
    Edge.CompStruct (pairEdge hX hX' l f hf) (pairEdge hX' hX'' l' f' hf')
      (pairEdge hX hX'' l'' f'' hf'') :=
  Edge.CompStruct.mk
    (pairsSimplex (ComposableArrows.mk₂ l l') (ComposableArrows.mk₂ f f') ht (fun i => by
      fin_cases i
      exacts [hX, hX', hX'']))
    (δ_pairsSimplex _ _ 2 _ _ (nerve.δ₂_mk₂_eq l l') (nerve.δ₂_mk₂_eq f f') _ rfl rfl)
    (δ_pairsSimplex _ _ 0 _ _ (nerve.δ₀_mk₂_eq l l') (nerve.δ₀_mk₂_eq f f') _ rfl rfl)
    (δ_pairsSimplex _ _ 1 _ _ ((nerve.δ₁_mk₂_eq l l').trans
      (congrArg ComposableArrows.mk₁ hl)) ((nerve.δ₁_mk₂_eq f f').trans
      (congrArg ComposableArrows.mk₁ h)) _ rfl rfl)

/-- The triangle lies over the triangle of the diagram. -/
theorem proj_pairTriangle (hX : IsSupportedPair j N d X) (hX' : IsSupportedPair j N d' X')
    (hX'' : IsSupportedPair j N d'' X'') (l : d ⟶ d') (l' : d' ⟶ d'') (l'' hl)
    (f : X ⟶ X') (f' : X' ⟶ X'') (f'' h hf hf' hf'' ht) :
    (supportedModulesProj Y N).app _
        (pairTriangle hX hX' hX'' l l' l'' hl f f' f'' h hf hf' hf'' ht).simplex =
      j.app (op ⦋2⦌) ((ComposableArrows.mk₂ l l' :) : (nerve D) _⦋2⦌) :=
  rfl

end DerivedGeometry.Prestack
