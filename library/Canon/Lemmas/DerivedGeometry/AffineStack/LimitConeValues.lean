import Canon.Lemmas.DerivedGeometry.AffineStack.PairExtension
import Canon.Lemmas.DerivedGeometry.AnimatedDG.TensorDesc
import Canon.Lemmas.DerivedGeometry.FlatDescent.LimitConeValues
import Canon.Lemmas.InfinityCat.JoinInduction

/-!
# Families of semifree algebras on the faces of a join that end in a diagram

A coherent family of semifree algebras on the faces of the join `Δ[n + 1] ⋆ Q` that ends in a
coherent diagram gives maps out of the algebra at the first level to the algebras with forms as
coefficients, compatible as pairs are, on the corner of the cube of levels and on the face through
the last level.  Compatible maps on the whole cube give simplices of maps with the laws of a
coherent family.

## Main definitions and results

* `DerivedGeometry.AlgebraLiftData`, with `exists_maps_to_pairs`, `coneExt` and `apexExt`.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat InfinityCat.ConeCylinder SimplicialCategory
  CoherentNerve

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {Q : Type (u + 1)} [Category.{u + 1} Q]
  {P₀ : Type u} [Category.{u} P₀]

/-- A family of semifree algebras on the faces of a join that ends in a diagram. -/
structure AlgebraLiftData (c : nerve (WithInitial Q) ⟶ DGAlgebra k) (u' : P₀ ⥤ Q) (n : ℕ) where
  /-- The objects. -/
  obj : WithInitial Q × Fin (n + 2) → (semifreeAlgebras k).Obj
  /-- The family. -/
  fam : CoherentNerve.Family (joinFaces Q n) obj
  /-- At the last level the family is the diagram. -/
  fam_lastSlice : ∀ {r : ℕ} (y : ComposableArrows (WithInitial P₀) r) i j d s,
    (⟨_, _, fam.app ⟨_, lastSlice_mem_joinFaces (y ⋙ WithInitial.map u')⟩ i j d s⟩ :
      Σ X Y : (semifreeAlgebras k).Obj, (sHom X Y).obj d) =
        ⟨_, _, ((show EnrichedFunctor SSet.{u} (SimplicialThickening (Level.{u} r))
          (semifreeAlgebras k).Obj from
            c.app (op ⦋r⦌) (y ⋙ WithInitial.map u')).map ⟨i⟩ ⟨j⟩).app d s⟩

namespace AlgebraLiftData

open JoinLiftData (transfer)

variable {c : nerve (WithInitial Q) ⟶ DGAlgebra k} {u' : P₀ ⥤ Q} {n m l : ℕ}
  (S : AlgebraLiftData c u' n)

/-- The algebra at an object of the diagram. -/
noncomputable abbrev algebraAt (c : nerve (WithInitial Q) ⟶ DGAlgebra k) (u' : P₀ ⥤ Q)
    (p : WithInitial P₀) : (semifreeAlgebras k).Obj :=
  unitDiagram.algebra c (WithInitial.map u') p

/-- The objects at the last level are those of the diagram. -/
theorem obj_last (p : WithInitial P₀) :
    S.obj ((WithInitial.map u').obj p, Fin.last (n + 1)) = algebraAt c u' p :=
  (congrArg Sigma.fst
    (S.fam_lastSlice (ComposableArrows.mk₀ p) ⟨0⟩ ⟨0⟩ (op ⦋0⦌) (Chains.id _ _))).trans
      (unitDiagram.obj_app_comp (c := c) (w := WithInitial.map u') (ComposableArrows.mk₀ p) ⟨0⟩)

/-- The algebra at the first level. -/
abbrev start : (semifreeAlgebras k).Obj :=
  S.obj (.star, 0)

/-- The map of algebras of a simplex of maps out of the first level. -/
noncomputable abbrev mapOf {p : WithInitial P₀} {d : SimplexCategoryᵒᵖ}
    (v : (sHom S.start (algebraAt c u' p)).obj d) :
    S.start.1 ⟶ unitDiagram.level c (WithInitial.map u') p d :=
  mapsUnderFormsEquiv S.start.1 (algebraAt c u' p).1 d v

/-- The map of a composite with a simplex of the diagram. -/
theorem mapOf_sComp {r : ℕ} (y : ComposableArrows (WithInitial P₀) r) (a b : Level.{u} r)
    {d : SimplexCategoryᵒᵖ} (v : (sHom S.start (algebraAt c u' (y.obj a.down))).obj d)
    (t : (Chains a b).obj d) :
    S.mapOf (sComp v (unitDiagram.arrow y a b t)) = S.mapOf v ≫
      ((unitDiagram c (WithInitial.map u')).levelMor y a b d t).algHom :=
  ((Category.assoc (constants S.start.1 d) (v.1.app d (𝟙 d)) _).symm.trans rfl :
      S.mapOf (sComp v (unitDiagram.arrow y a b t)) =
        S.mapOf v ≫ (unitDiagram.arrow (c := c) (w := WithInitial.map u') y a b t).1.app d
          (𝟙 d)).trans
    (congrArg (fun g => S.mapOf v ≫ g) (unitDiagram.arrow_app y a b d t))

variable (σ : (⊤ : (nerve P₀).Subcomplex).obj (op ⦋m⦌)) {i j : Level.{u} m} {d : SimplexCategoryᵒᵖ}

/-- The family on a chain at the last level is the diagram. -/
theorem fam_baseChain (t : (Chains i j).obj d) :
    (⟨_, _, S.fam.app ⟨baseChain n (transfer u' σ), baseChain_mem _⟩ i j d t⟩ :
      Σ X Y : (semifreeAlgebras k).Obj, (sHom X Y).obj d) =
        ⟨_, _, unitDiagram.arrow (c := c) (w := WithInitial.map u')
          ((σ.1 : ComposableArrows P₀ m) ⋙ WithInitial.incl) i j t⟩ :=
  ((sigma_app_of_eq S.fam (y := ⟨_, lastSlice_mem_joinFaces _⟩)
    (JoinLiftData.baseChain_transfer σ) i j d t).trans (S.fam_lastSlice _ i j d t)).trans
      (mk_sCast _ _ _).symm

/-- The family on the cone on a chain at the last level is the diagram. -/
theorem fam_lastCone (t : (Chains (apex m) (aboveApex m j)).obj d) :
    (⟨_, _, S.fam.app ⟨lastCone n (transfer u' σ), lastCone_mem _⟩ (apex m) (aboveApex m j) d t⟩ :
      Σ X Y : (semifreeAlgebras k).Obj, (sHom X Y).obj d) =
        ⟨_, _, unitDiagram.arrow (c := c) (w := WithInitial.map u')
          (apexChain (σ.1 : ComposableArrows P₀ m)) (apex m) (aboveApex m j) t⟩ :=
  ((sigma_app_of_eq S.fam (y := ⟨_, lastSlice_mem_joinFaces _⟩)
    (JoinLiftData.lastCone_transfer σ) _ _ d t).trans (S.fam_lastSlice _ _ _ d t)).trans
      (mk_sCast _ _ _).symm

/-- The simplex of maps of the family on the corner. -/
noncomputable def cornerMap (j : Level.{u} m)
    (b : (Chains (cubeVertex n (⟨0⟩ : Level.{u} (n + 1))) (topVertex n)).obj d)
    (hb : b ∈ (levelCorner n).obj d) (s : (Chains (apex m) (aboveApex m j)).obj d) :
    (sHom S.start (algebraAt c u' (.of ((σ.1 : ComposableArrows P₀ m).obj j.down)))).obj d :=
  sCast rfl (S.obj_last (.of _)) (cornerValue S.fam (transfer u' σ) j b hb s)

/-- The simplex of maps of the family on the face through the last level. -/
noncomputable def faceMap (q : (Chains (⟨0⟩ : Level.{u} (n + 1)) ⟨Fin.last (n + 1)⟩).obj d)
    (hq : (cubeFace n).app d q ∈ (levelCorner n).obj d) :
    (sHom S.start (algebraAt c u' .star)).obj d :=
  sCast rfl (S.obj_last .star) (faceValue S.fam q hq)

variable {b : (Chains (cubeVertex n (⟨0⟩ : Level.{u} (n + 1))) (topVertex n)).obj d}
  {q : (Chains (⟨0⟩ : Level.{u} (n + 1)) ⟨Fin.last (n + 1)⟩).obj d}
  (hb : b ∈ (levelCorner n).obj d) (hq : (cubeFace n).app d q ∈ (levelCorner n).obj d)
  (s : (Chains (apex m) (aboveApex m j)).obj d)

/-- The simplices on the corner commute with the simplicial operators. -/
theorem cornerMap_map {d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (hb' : (Chains _ _).map θ b ∈ (levelCorner n).obj d') :
    S.cornerMap σ j ((Chains _ _).map θ b) hb' ((Chains _ _).map θ s) =
      (sHom _ _).map θ (S.cornerMap σ j b hb s) := by
  unfold cornerMap
  exact (congrArg (sCast _ _) (cornerValue_map S.fam (ρ := transfer u' σ) hb s θ hb')).trans
    (sCast_map _ _ θ _).symm

omit σ in
/-- The simplices on the face commute with the simplicial operators. -/
theorem faceMap_map {d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (hq' : (cubeFace n).app d' ((Chains _ _).map θ q) ∈ (levelCorner n).obj d') :
    S.faceMap ((Chains _ _).map θ q) hq' = (sHom _ _).map θ (S.faceMap q hq) :=
  (congrArg (sCast _ _) (faceValue_map S.fam hq θ hq')).trans (sCast_map _ _ θ _).symm

/-- The simplices on the corner are natural in the chain. -/
theorem cornerMap_comap (f : ⦋l⦌ ⟶ ⦋m⦌) (i : Level.{u} l)
    (s : (Chains (apex l) (aboveApex l i)).obj d) :
    S.cornerMap σ (levelMap f i) b hb (Chains.push (coneMap f) s) =
      S.cornerMap (((⊤ : (nerve P₀).Subcomplex) : SSet.{u}).map f.op σ) i b hb s :=
  congrArg (sCast _ _) (cornerValue_comap S.fam hb f i s)

/-- The simplices on the corner absorb the chain of the base. -/
theorem cornerMap_comp (s : (Chains (apex m) (aboveApex m i)).obj d) (t : (Chains i j).obj d) :
    S.cornerMap σ j b hb (Chains.comp s (Chains.push (aboveApex m) t)) =
      sComp (S.cornerMap σ i b hb s)
        (unitDiagram.arrow (c := c) (w := WithInitial.map u')
          ((σ.1 : ComposableArrows P₀ m) ⋙ WithInitial.incl) i j t) := by
  apply eq_of_sigma_eq
  refine (mk_sCast _ _ _).trans ?_
  rw [cornerValue_comp]
  exact sigma_sComp_congr (mk_sCast _ _ _).symm (S.fam_baseChain σ t)

/-- Through the last level the simplex on the corner is the composite with that on the face. -/
theorem cornerMap_last : S.cornerMap σ j ((cubeFace n).app d q) hq s = sComp (S.faceMap q hq)
    (unitDiagram.arrow (c := c) (w := WithInitial.map u') (apexChain (σ.1 : ComposableArrows P₀ m))
      (apex m) (aboveApex m j) s) := by
  apply eq_of_sigma_eq
  refine (mk_sCast _ _ _).trans ?_
  rw [cornerValue_cubeFace]
  exact sigma_sComp_congr (mk_sCast _ _ _).symm (S.fam_lastCone σ s)

omit σ in
/-- The map of a simplex that is a composite with a chain of the diagram. -/
theorem mapOf_hom_of_eq_sComp {r : ℕ} (y : ComposableArrows (WithInitial P₀) r) (a e : Level.{u} r)
    {v : (sHom S.start (algebraAt c u' (y.obj a.down))).obj d}
    {v' : (sHom S.start (algebraAt c u' (y.obj e.down))).obj d} {t : (Chains a e).obj d}
    (h : v' = sComp v (unitDiagram.arrow y a e t)) :
    (S.mapOf v').hom = (S.mapOf v).hom ≫
      ((unitDiagram c (WithInitial.map u')).levelMor y a e d t).algHom.hom := by
  subst h
  exact congrArg InducedCategory.Hom.hom (S.mapOf_sComp y a e v t)

/-- The maps of the corner absorb the chain of the base. -/
theorem mapOf_cornerMap_comp (s : (Chains (apex m) (aboveApex m i)).obj d)
    (t : (Chains i j).obj d) :
    (S.mapOf (S.cornerMap σ j b hb (Chains.comp s (Chains.push (aboveApex m) t)))).hom =
      (S.mapOf (S.cornerMap σ i b hb s)).hom ≫ ((unitDiagram c (WithInitial.map u')).levelMor
        ((σ.1 : ComposableArrows P₀ m) ⋙ WithInitial.incl) i j d t).algHom.hom :=
  S.mapOf_hom_of_eq_sComp ((σ.1 : ComposableArrows P₀ m) ⋙ WithInitial.incl) i j
    (S.cornerMap_comp σ hb s t)

/-- Through the last level the maps of the corner are those of the face. -/
theorem mapOf_cornerMap_last :
    (S.mapOf (S.cornerMap σ j ((cubeFace n).app d q) hq s)).hom =
      (S.mapOf (S.faceMap q hq)).hom ≫ ((unitDiagram c (WithInitial.map u')).levelMor
        (apexChain (σ.1 : ComposableArrows P₀ m)) (apex m) (aboveApex m j) d s).algHom.hom :=
  S.mapOf_hom_of_eq_sComp (apexChain (σ.1 : ComposableArrows P₀ m)) (apex m) (aboveApex m j)
    (S.cornerMap_last σ hq s)

omit σ in
/-- The maps of the family on the corner and on the face. -/
noncomputable def cornerScalars :
    (unitDiagram c (WithInitial.map u')).PairScalars
      (SSet.Subcomplex.fromPreimage (levelCorner.{u} n) (cubeFace n)) S.start.1.obj where
  cone i := (S.mapOf (S.cornerMap i.σ i.j i.b.1 i.b.2 i.s)).hom
  apex _ x := (S.mapOf (S.faceMap x.1 x.2)).hom
  cone_map i d' θ := congrArg InducedCategory.Hom.hom
    ((congrArg (fun v => S.mapOf v) (S.cornerMap_map i.σ i.b.2 i.s θ
      ((levelCorner n).map θ i.b.2))).trans (mapsUnderFormsEquiv_map θ _))
  cone_comap f σ j _ b s := congrArg (fun v => (S.mapOf v).hom) (S.cornerMap_comap σ b.2 f j s)
  cone_comp σ i j _ b s t := S.mapOf_cornerMap_comp σ b.2 s t
  apex_map θ x := congrArg InducedCategory.Hom.hom
    ((congrArg (fun v => S.mapOf v) (S.faceMap_map x.2 θ
      (((levelCorner n).preimage (cubeFace n)).map θ x.2))).trans (mapsUnderFormsEquiv_map θ _))
  compat σ j _ x s := S.mapOf_cornerMap_last σ x.2 s

omit σ in
/-- If the cone of the diagram is a quasi-isomorphism, compatible maps out of the algebra at the
first level restrict to those of the family on the corner and on the face. -/
theorem exists_maps_to_pairs [Algebra ℚ k]
    (hΦ : IsQuasiIsoAtVertices (unitDiagram c (WithInitial.map u')).complex.apexConeMap) :
    ∃ ψ : (unitDiagram c (WithInitial.map u')).PairScalars (cubeFace.{u} n) S.start.1.obj,
      (∀ i, ψ.cone (ModuleDiagram.subIndex i) = S.cornerScalars.cone i) ∧
        ∀ d (x : ((levelCorner.{u} n).preimage (cubeFace n)).obj d),
          ψ.apex d x.1 = S.cornerScalars.apex d x :=
  unitDiagram.exists_pairScalars_extension S.cornerScalars
    (fun p _ g τ w => exists_lift_of_cubeCorner
      (show cubeVertex.{u} n ⟨0⟩ < cubeVertex n ⟨Fin.last (n + 1)⟩ from Nat.succ_pos n)
      (cubeVertex_lt_top _) p g τ w) hΦ S.start.2

variable (ψ : (unitDiagram c (WithInitial.map u')).PairScalars (cubeFace.{u} n) S.start.1.obj)

/-- The simplex of maps of compatible maps at an index of cones. -/
noncomputable def coneExt (j : Level.{u} m)
    (b : (Chains (cubeVertex n (⟨0⟩ : Level.{u} (n + 1))) (topVertex n)).obj d)
    (s : (Chains (apex m) (aboveApex m j)).obj d) :
    (sHom S.start (algebraAt c u' (.of ((σ.1 : ComposableArrows P₀ m).obj j.down)))).obj d :=
  (mapsUnderFormsEquiv S.start.1 (algebraAt c u' _).1 d).symm
    (ObjectProperty.homMk (ψ.cone ⟨m, σ, j, d, b, s⟩))

/-- The simplex of maps of compatible maps at the initial object. -/
noncomputable def apexExt (q : (Chains (⟨0⟩ : Level.{u} (n + 1)) ⟨Fin.last (n + 1)⟩).obj d) :
    (sHom S.start (algebraAt c u' .star)).obj d :=
  (mapsUnderFormsEquiv S.start.1 (algebraAt c u' .star).1 d).symm
    (ObjectProperty.homMk (ψ.apex d q))

/-- The map of the simplex is the given one. -/
theorem mapOf_coneExt (b : (Chains (cubeVertex n (⟨0⟩ : Level.{u} (n + 1))) (topVertex n)).obj d) :
    S.mapOf (S.coneExt σ ψ j b s) = ObjectProperty.homMk (ψ.cone ⟨m, σ, j, d, b, s⟩) :=
  Equiv.apply_symm_apply _ _

omit σ in
/-- The map of the simplex at the initial object is the given one. -/
theorem mapOf_apexExt (q : (Chains (⟨0⟩ : Level.{u} (n + 1)) ⟨Fin.last (n + 1)⟩).obj d) :
    S.mapOf (S.apexExt ψ q) = ObjectProperty.homMk (ψ.apex d q) :=
  Equiv.apply_symm_apply _ _

omit σ in
/-- Simplices of maps are known from their maps. -/
theorem ext_of_mapOf {p : WithInitial P₀} {v v' : (sHom S.start (algebraAt c u' p)).obj d}
    (h : (S.mapOf v).hom = (S.mapOf v').hom) : v = v' :=
  (mapsUnderFormsEquiv S.start.1 (algebraAt c u' p).1 d).injective (ObjectProperty.hom_ext _ h)

omit σ in
/-- A simplex whose map is that of another followed by a chain of the diagram is their
composite. -/
theorem eq_sComp_arrow {r : ℕ} (y : ComposableArrows (WithInitial P₀) r) (a e : Level.{u} r)
    {v : (sHom S.start (algebraAt c u' (y.obj a.down))).obj d}
    {v' : (sHom S.start (algebraAt c u' (y.obj e.down))).obj d} (t : (Chains a e).obj d)
    {f : S.start.1.obj ⟶ (unitDiagram.level c (WithInitial.map u') (y.obj a.down) d).obj}
    {f' : S.start.1.obj ⟶ (unitDiagram.level c (WithInitial.map u') (y.obj e.down) d).obj}
    (hv : (S.mapOf v).hom = f) (hv' : (S.mapOf v').hom = f')
    (h : f' = f ≫ ((unitDiagram c (WithInitial.map u')).levelMor y a e d t).algHom.hom) :
    v' = sComp v (unitDiagram.arrow y a e t) := by
  subst hv hv'
  exact S.ext_of_mapOf (h.trans (congrArg InducedCategory.Hom.hom (S.mapOf_sComp y a e v t)).symm)

/-- The simplices commute with the simplicial operators. -/
theorem coneExt_map {d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (b : (Chains (cubeVertex n (⟨0⟩ : Level.{u} (n + 1))) (topVertex n)).obj d) :
    S.coneExt σ ψ j ((Chains _ _).map θ b) ((Chains _ _).map θ s) =
      (sHom _ _).map θ (S.coneExt σ ψ j b s) := by
  refine S.ext_of_mapOf ((congrArg InducedCategory.Hom.hom (S.mapOf_coneExt σ _ ψ _)).trans ?_)
  refine (ψ.cone_map ⟨m, σ, j, d, b, s⟩ θ).trans ?_
  exact congrArg InducedCategory.Hom.hom ((congrArg (fun f => f ≫ _)
    (S.mapOf_coneExt σ s ψ b).symm).trans (mapsUnderFormsEquiv_map θ _).symm)

omit σ in
/-- The simplices at the initial object commute with the simplicial operators. -/
theorem apexExt_map {d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (q : (Chains (⟨0⟩ : Level.{u} (n + 1)) ⟨Fin.last (n + 1)⟩).obj d) :
    S.apexExt ψ ((Chains _ _).map θ q) = (sHom _ _).map θ (S.apexExt ψ q) := by
  refine S.ext_of_mapOf ((congrArg InducedCategory.Hom.hom (S.mapOf_apexExt ψ _)).trans ?_)
  refine (ψ.apex_map θ q).trans ?_
  exact congrArg InducedCategory.Hom.hom ((congrArg (fun f => f ≫ _)
    (S.mapOf_apexExt ψ q).symm).trans (mapsUnderFormsEquiv_map θ _).symm)

/-- The simplices are natural in the chain. -/
theorem coneExt_comap (f : ⦋l⦌ ⟶ ⦋m⦌) (i : Level.{u} l)
    (b : (Chains (cubeVertex n (⟨0⟩ : Level.{u} (n + 1))) (topVertex n)).obj d)
    (s : (Chains (apex l) (aboveApex l i)).obj d) :
    S.coneExt σ ψ (levelMap f i) b (Chains.push (coneMap f) s) =
      S.coneExt (((⊤ : (nerve P₀).Subcomplex) : SSet.{u}).map f.op σ) ψ i b s :=
  congrArg (fun g => (mapsUnderFormsEquiv S.start.1 (algebraAt c u'
      (.of ((σ.1 : ComposableArrows P₀ m).obj (levelMap f i).down))).1 d).symm
        (ObjectProperty.homMk g)) (ψ.cone_comap f σ i d b s)

/-- The simplices absorb the chain of the base. -/
theorem coneExt_comp (b : (Chains (cubeVertex n (⟨0⟩ : Level.{u} (n + 1))) (topVertex n)).obj d)
    (s : (Chains (apex m) (aboveApex m i)).obj d) (t : (Chains i j).obj d) :
    S.coneExt σ ψ j b (Chains.comp s (Chains.push (aboveApex m) t)) =
      sComp (S.coneExt σ ψ i b s) (unitDiagram.arrow (c := c) (w := WithInitial.map u')
        ((σ.1 : ComposableArrows P₀ m) ⋙ WithInitial.incl) i j t) := by
  exact S.eq_sComp_arrow ((σ.1 : ComposableArrows P₀ m) ⋙ WithInitial.incl) i j t
    (congrArg InducedCategory.Hom.hom (S.mapOf_coneExt σ s ψ b))
    (congrArg InducedCategory.Hom.hom (S.mapOf_coneExt σ _ ψ b)) (ψ.cone_comp σ i j d b s t)

/-- Through the last level a simplex is the composite with that at the initial object. -/
theorem coneExt_last (q : (Chains (⟨0⟩ : Level.{u} (n + 1)) ⟨Fin.last (n + 1)⟩).obj d) :
    S.coneExt σ ψ j ((cubeFace n).app d q) s = sComp (S.apexExt ψ q)
      (unitDiagram.arrow (c := c) (w := WithInitial.map u')
        (apexChain (σ.1 : ComposableArrows P₀ m)) (apex m) (aboveApex m j) s) := by
  exact S.eq_sComp_arrow (apexChain (σ.1 : ComposableArrows P₀ m)) (apex m) (aboveApex m j) s
    (congrArg InducedCategory.Hom.hom (S.mapOf_apexExt ψ q))
    (congrArg InducedCategory.Hom.hom (S.mapOf_coneExt σ s ψ _)) (ψ.compat σ j d q s)

/-- With the maps of the family on the corner the simplices there are those of the family. -/
theorem coneExt_eq_cornerMap
    (h : ∀ i, ψ.cone (ModuleDiagram.subIndex i) = S.cornerScalars.cone i) :
    S.coneExt σ ψ j b s = S.cornerMap σ j b hb s :=
  S.ext_of_mapOf ((congrArg InducedCategory.Hom.hom (S.mapOf_coneExt σ s ψ b)).trans
    (h ⟨m, σ, j, d, ⟨b, hb⟩, s⟩))

omit σ in
/-- With the maps of the family on the face the simplices there are those of the family. -/
theorem apexExt_eq_faceMap
    (h : ∀ d (x : ((levelCorner.{u} n).preimage (cubeFace n)).obj d),
      ψ.apex d x.1 = S.cornerScalars.apex d x) :
    S.apexExt ψ q = S.faceMap q hq :=
  S.ext_of_mapOf ((congrArg InducedCategory.Hom.hom (S.mapOf_apexExt ψ q)).trans (h d ⟨q, hq⟩))

end AlgebraLiftData

end DerivedGeometry
