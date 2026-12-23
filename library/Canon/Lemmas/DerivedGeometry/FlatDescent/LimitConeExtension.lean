import Canon.Lemmas.DerivedGeometry.FlatDescent.LimitConeValues
import Canon.Lemmas.DerivedGeometry.FlatDescent.PairHom
import Canon.Lemmas.InfinityCat.JoinInduction

/-!
# Maps into pairs as simplices of maps of single modules

Let a family of single modules on the faces of a join end in a diagram of modules.  A map of the
module at the first level into the pairs of cones and elements gives a simplex of maps at every
chain of paths through all the levels, with the laws of a coherent family.  If the cone of the
value at the initial object is a quasi-isomorphism, one can have the values of the given family
where they are known, so the family extends over the join.

## Main results

* `DerivedGeometry.JoinLiftData.exists_hom_to_pairs`;
* `DerivedGeometry.JoinLiftData.exists_lift`.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat InfinityCat.ConeCylinder DerivedGeometry.Koszul
  SimplicialCategory CoherentNerve

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The map of modules of a morphism at a position alone over its position, over given scalars. -/
theorem exists_hom_genValue {X : SemifreeTuple k} {d : SimplexCategoryᵒᵖ} {Z : ModuleTuple.{u} k}
    (G : X.level d ⟶ Z) {a : Fin X.index.card} {b : Fin Z.index.card}
    (h : fibre G.indexHom b = {a}) {ψ : X.alg.1.obj ⟶ Z.alg.obj}
    (e : SemifreeTuple.scalarsHom G.algHom = ψ) :
    ∃ f : (X.obj a).toDGModule ⟶ DGModule.restrictScalars ψ (Z.obj b),
      ∀ g, f.toLinearMap ((X.obj a).gen g).val = (SemifreeTuple.genValue G h g).1 := by
  subst e
  exact ⟨SemifreeTuple.genHom G h, SemifreeTuple.genHom_gen G h⟩

variable {Q : Type (u + 1)} [Category.{u + 1} Q] {P₀ : Type u} [Category.{u} P₀]

namespace JoinLiftData

variable {u' : P₀ ⥤ Q} {D : ModuleDiagram k (WithInitial P₀)} {n : ℕ} (S : JoinLiftData u' D n)

/-- The module at the first level. -/
noncomputable abbrev startModule : SemifreeModule S.start.alg.1.obj :=
  S.start.obj S.startPos

section Generators

variable {m l : ℕ} (σ : (⊤ : (nerve P₀).Subcomplex).obj (op ⦋m⦌)) {i j : Level.{u} m}
  {d : SimplexCategoryᵒᵖ}

omit σ in
/-- Restriction keeps the position alone in the fibre. -/
theorem fibre_map {p : WithInitial P₀}
    {v : (sHom (C := (moduleTuples k).Obj) S.start (D.tuple p)).obj d}
    (hv : fibre (v.1.app d (𝟙 d)).indexHom (D.position p) = {S.startPos})
    {d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') :
    fibre (((sHom (C := (moduleTuples k).Obj) S.start (D.tuple p)).map θ v).1.app d'
      (𝟙 d')).indexHom (D.position p) = {S.startPos} := by
  refine S.fibre_eq fun a => ?_
  have h₁ := indexHom_restrict k v.1 (𝟙 d) θ
  rw [Category.id_comp] at h₁
  change ((v.1.app d' (θ ≫ 𝟙 d')).indexHom a) ≠ none
  rw [Category.comp_id, h₁]
  exact S.indexHom_ne_none_of_fibre hv a

omit σ in
/-- Composition with a simplex of the diagram keeps the position alone in the fibre. -/
theorem fibre_sComp {r : ℕ} (y : ComposableArrows (WithInitial P₀) r) (a c : Level.{u} r)
    {v : (sHom (C := (moduleTuples k).Obj) S.start (D.tuple (y.obj a.down))).obj d}
    (hv : fibre (v.1.app d (𝟙 d)).indexHom (D.position _) = {S.startPos})
    (t : (Chains a c).obj d) :
    fibre ((sComp v ((D.diagram y).app a c d t)).1.app d (𝟙 d)).indexHom (D.position _) =
      {S.startPos} := by
  refine S.fibre_eq (indexHom_sComp_ne_none _ _ (S.indexHom_ne_none_of_fibre hv) fun e => ?_)
  change (D.levelMor y a c d t).indexHom e ≠ none
  rw [mem_fibre.1 ((D.fibre_levelMor y a c d t).symm ▸ Finset.mem_singleton.2 (D.eq_position _ e) :
    e ∈ fibre (D.levelMor y a c d t).indexHom (D.position (y.obj c.down)))]
  exact Option.some_ne_none _

omit σ in
/-- A value composed with a simplex of the diagram has the images of the values on generators. -/
theorem genValue_sComp {r : ℕ} (y : ComposableArrows (WithInitial P₀) r) (a c : Level.{u} r)
    (t : (Chains a c).obj d)
    {w : (sHom (C := (moduleTuples k).Obj) S.start (D.tuple (y.obj c.down))).obj d}
    {v : (sHom (C := (moduleTuples k).Obj) S.start (D.tuple (y.obj a.down))).obj d}
    (e : w = sComp v ((D.diagram y).app a c d t))
    (hw : fibre (w.1.app d (𝟙 d)).indexHom (D.position (y.obj c.down)) = {S.startPos})
    (hv : fibre (v.1.app d (𝟙 d)).indexHom (D.position (y.obj a.down)) = {S.startPos})
    (g : S.startModule.basis) :
    SemifreeTuple.genValue (w.1.app d (𝟙 d)) hw g =
      ModuleTuple.onDegree (D.levelMor y a c d t) (D.fibre_levelMor y a c d t) _
        (SemifreeTuple.genValue (v.1.app d (𝟙 d)) hv g) := by
  subst e
  exact (SemifreeTuple.genValue_congr _ _ (ModuleDiagram.sComp_app v _) hw g).trans
    (SemifreeTuple.genValue_comp _ hv (D.levelMor y a c d t) (D.fibre_levelMor y a c d t) hw g)

variable {b : (Chains (cubeVertex n (⟨0⟩ : Level.{u} (n + 1))) (topVertex n)).obj d}
  (hb : b ∈ (levelCorner n).obj d)
  {q : (Chains (⟨0⟩ : Level.{u} (n + 1)) ⟨Fin.last (n + 1)⟩).obj d}
  (hq : (cubeFace n).app d q ∈ (levelCorner n).obj d)
  (s : (Chains (apex m) (aboveApex m j)).obj d) (g : S.startModule.basis)

/-- The values on generators on the corner commute with the simplicial operators. -/
theorem genValue_cornerMap_map {d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (hb' : (Chains _ _).map θ b ∈ (levelCorner n).obj d') :
    SemifreeTuple.genValue
        ((S.cornerMap σ j _ hb' ((Chains _ _).map θ s)).1.app d' (𝟙 d'))
        (S.fibre_eq (S.cornerMap_ne_none σ hb' _)) g =
      ((D.tuple _).degreePart (D.position _) _).map θ
        (SemifreeTuple.genValue ((S.cornerMap σ j b hb s).1.app d (𝟙 d))
          (S.fibre_eq (S.cornerMap_ne_none σ hb s)) g) :=
  have h := S.fibre_eq (S.cornerMap_ne_none σ hb s)
  (SemifreeTuple.genValue_congr _ _
    (congrArg (fun v => v.1.app d' (𝟙 d')) (S.cornerMap_map σ hb s θ hb'))
    (S.fibre_map h θ) g).trans
    (genValue_map (X := S.start) (S.cornerMap σ j b hb s).1 θ h (S.fibre_map h θ) g)

/-- The values on generators on the corner are natural in the chain. -/
theorem genValue_cornerMap_comap (f : ⦋l⦌ ⟶ ⦋m⦌) (i : Level.{u} l)
    (s : (Chains (apex l) (aboveApex l i)).obj d) :
    SemifreeTuple.genValue
        ((S.cornerMap σ (levelMap f i) b hb (Chains.push (coneMap f) s)).1.app d (𝟙 d))
        (S.fibre_eq (S.cornerMap_ne_none σ hb _)) g =
      SemifreeTuple.genValue
        ((S.cornerMap (((⊤ : (nerve P₀).Subcomplex) : SSet.{u}).map f.op σ) i b hb s).1.app d (𝟙 d))
        (S.fibre_eq (S.cornerMap_ne_none _ hb s)) g :=
  SemifreeTuple.genValue_congr _ _
    (congrArg (fun v => v.1.app d (𝟙 d)) (S.cornerMap_comap σ hb f i s)) _ g

/-- The values on generators on the corner absorb the chain of the base. -/
theorem genValue_cornerMap_comp (s : (Chains (apex m) (aboveApex m i)).obj d)
    (t : (Chains i j).obj d) :
    SemifreeTuple.genValue
        ((S.cornerMap σ j b hb (Chains.comp s (Chains.push (aboveApex m) t))).1.app d (𝟙 d))
        (S.fibre_eq (S.cornerMap_ne_none σ hb _)) g =
      ModuleTuple.onDegree (D.levelMor ((σ.1 : ComposableArrows P₀ m) ⋙ WithInitial.incl) i j d t)
        (D.fibre_levelMor _ i j d t) _
        (SemifreeTuple.genValue ((S.cornerMap σ i b hb s).1.app d (𝟙 d))
          (S.fibre_eq (S.cornerMap_ne_none σ hb s)) g) :=
  S.genValue_sComp ((σ.1 : ComposableArrows P₀ m) ⋙ WithInitial.incl) i j t
    (S.cornerMap_comp σ hb s t) _ (S.fibre_eq (S.cornerMap_ne_none σ hb s)) g

/-- Through the last level the values on generators on the corner are the images of those on
the face. -/
theorem genValue_cornerMap_last :
    SemifreeTuple.genValue
        ((S.cornerMap σ j ((cubeFace n).app d q) hq s).1.app d (𝟙 d))
        (S.fibre_eq (S.cornerMap_ne_none σ hq s)) g =
      ModuleTuple.onDegree
        (D.levelMor (apexChain (σ.1 : ComposableArrows P₀ m)) (apex m) (aboveApex m j) d s)
        (D.fibre_levelMor _ _ _ d s) _
        (SemifreeTuple.genValue ((S.faceMap q hq).1.app d (𝟙 d))
          (S.fibre_eq (S.faceMap_ne_none hq)) g) :=
  S.genValue_sComp (apexChain (σ.1 : ComposableArrows P₀ m)) (apex m) (aboveApex m j) s
    (S.cornerMap_last σ hq s) _ (S.fibre_eq (S.faceMap_ne_none hq)) g

omit σ in
/-- The values on generators on the face commute with the simplicial operators. -/
theorem genValue_faceMap_map {d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (hq' : (cubeFace n).app d' ((Chains _ _).map θ q) ∈ (levelCorner n).obj d') :
    SemifreeTuple.genValue ((S.faceMap _ hq').1.app d' (𝟙 d'))
        (S.fibre_eq (S.faceMap_ne_none hq')) g =
      ((D.tuple _).degreePart (D.position _) _).map θ
        (SemifreeTuple.genValue ((S.faceMap q hq).1.app d (𝟙 d))
          (S.fibre_eq (S.faceMap_ne_none hq)) g) :=
  have h := S.fibre_eq (S.faceMap_ne_none hq)
  (SemifreeTuple.genValue_congr _ _
    (congrArg (fun v => v.1.app d' (𝟙 d')) (S.faceMap_map hq θ hq'))
    (S.fibre_map h θ) g).trans
    (genValue_map (X := S.start) (S.faceMap q hq).1 θ h (S.fibre_map h θ) g)

end Generators

/-- If the cone of the value is a quasi-isomorphism, the module at the first level maps to pairs
with the values of the family on the corner and on the face. -/
theorem exists_hom_to_pairs [Algebra ℚ k] (hΦ : IsQuasiIsoAtVertices D.complex.apexConeMap) :
    ∃ φ : S.startModule.toDGModule ⟶ ModuleDiagram.pairModule S.scalars,
      (∀ (m : ℕ) (σ : (⊤ : (nerve P₀).Subcomplex).obj (op ⦋m⦌)) (j : Level.{u} m) d b
        (hb : b ∈ (levelCorner n).obj d) s g,
        (S.scalars.evalCone ⟨m, σ, j, d, b, s⟩).toLinearMap
            (φ.toLinearMap (S.startModule.gen g).val) =
          (SemifreeTuple.genValue ((S.cornerMap σ j b hb s).1.app d (𝟙 d))
            (S.fibre_eq (S.cornerMap_ne_none σ hb s)) g).1) ∧
      ∀ d q (hq : (cubeFace n).app d q ∈ (levelCorner n).obj d) g,
        (S.scalars.evalApex d q).toLinearMap
            (φ.toLinearMap (S.startModule.gen g).val) =
          (SemifreeTuple.genValue ((S.faceMap q hq).1.app d (𝟙 d))
            (S.fibre_eq (S.faceMap_ne_none hq)) g).1 := by
  choose a ha using fun i : ModuleDiagram.ConeIndex (⊤ : (nerve P₀).Subcomplex)
      ((levelCorner.{u} n) : SSet.{u}) =>
    exists_hom_genValue ((S.cornerMap i.σ i.j i.b.1 i.b.2 i.s).1.app i.d (𝟙 i.d))
      (S.fibre_eq (S.cornerMap_ne_none i.σ i.b.2 i.s))
      (ψ := S.scalars.cone (ModuleDiagram.subIndex i))
      (congrArg S.scalarsOf (S.map_cornerMap i.σ i.b.2 i.s))
  choose f hf using fun (d : SimplexCategoryᵒᵖ)
      (q : (Chains (⟨0⟩ : Level.{u} (n + 1)) ⟨Fin.last (n + 1)⟩).obj d)
      (hq : (cubeFace n).app d q ∈ (levelCorner n).obj d) =>
    exists_hom_genValue ((S.faceMap q hq).1.app d (𝟙 d)) (S.fibre_eq (S.faceMap_ne_none hq))
      (ψ := S.scalars.apex d q) (congrArg S.scalarsOf (S.map_faceMap hq))
  refine (ModuleDiagram.exists_pairModule_hom (ψ := S.scalars) (levelCorner n)
    (fun p _ g τ w => exists_lift_of_cubeCorner
      (show cubeVertex.{u} n ⟨0⟩ < cubeVertex n ⟨Fin.last (n + 1)⟩ from Nat.succ_pos n)
      (cubeVertex_lt_top _) p g τ w) hΦ S.startModule a f (fun g => ?_)).imp fun φ hφ =>
    ⟨fun m σ j d b hb s g => (hφ.1 ⟨m, σ, j, d, ⟨b, hb⟩, s⟩ g).trans (ha _ g),
      fun d q hq g => (hφ.2 d q hq g).trans (hf d q hq g)⟩
  refine ⟨⟨fun m σ j d b s => SemifreeTuple.genValue ((S.cornerMap σ j b.1 b.2 s).1.app d (𝟙 d))
        (S.fibre_eq (S.cornerMap_ne_none σ b.2 s)) g,
      fun m σ j d d' θ b s => ?_, fun l m ff σ j d b s => ?_, fun m σ i j d b s t => ?_⟩,
    fun d x => SemifreeTuple.genValue ((S.faceMap x.1 x.2).1.app d (𝟙 d))
      (S.fibre_eq (S.faceMap_ne_none x.2)) g,
    fun i => ha i g, fun d x hx => hf d x hx g, fun d d' θ x => ?_, fun m σ j d x s => ?_⟩
  · exact S.genValue_cornerMap_map σ b.2 s g θ ((levelCorner n).map θ b.2)
  · exact S.genValue_cornerMap_comap σ b.2 g ff j s
  · exact S.genValue_cornerMap_comp σ b.2 g s t
  · exact S.genValue_faceMap_map x.2 g θ (((levelCorner n).preimage (cubeFace n)).map θ x.2)
  · exact S.genValue_cornerMap_last σ x.2 s g

variable (φ : S.startModule.toDGModule ⟶ ModuleDiagram.pairModule S.scalars)
  {m l : ℕ} (σ : (⊤ : (nerve P₀).Subcomplex).obj (op ⦋m⦌)) {i j : Level.{u} m}
  {d : SimplexCategoryᵒᵖ}

/-- A map to pairs at an index of cones comes from a simplex of maps over the algebra part. -/
theorem exists_coneExt (j : Level.{u} m)
    (b : (Chains (cubeVertex n (⟨0⟩ : Level.{u} (n + 1))) (topVertex n)).obj d)
    (s : (Chains (apex m) (aboveApex m j)).obj d) :
    ∃ (v : (sHom (C := (moduleTuples k).Obj) S.start
        (D.tuple (.of ((σ.1 : ComposableArrows P₀ m).obj j.down)))).obj d)
      (hv : fibre (v.1.app d (𝟙 d)).indexHom (D.position _) = {S.startPos}),
      ((moduleTuplesToAlgebras k).map _ _).app d v = S.algCone σ j b s ∧ ∀ g,
        (SemifreeTuple.genValue (v.1.app d (𝟙 d)) hv g).1 =
          (S.scalars.evalCone ⟨m, σ, j, d, b, s⟩).toLinearMap
            (φ.toLinearMap (S.startModule.gen g).val) := by
  obtain ⟨v, hv, hvA, hvg⟩ := exists_tupleSimplex_of_hom (X := S.start) (S.card_obj _)
    (D.card_tuple _) S.startPos (D.position _) (S.algCone σ j b s)
    (φ ≫ S.scalars.evalCone ⟨m, σ, j, d, b, s⟩)
  exact ⟨v, hv, Subtype.ext hvA, hvg⟩

omit σ in
/-- A map to pairs at the initial object comes from a simplex of maps over the algebra part. -/
theorem exists_apexExt (q : (Chains (⟨0⟩ : Level.{u} (n + 1)) ⟨Fin.last (n + 1)⟩).obj d) :
    ∃ (v : (sHom (C := (moduleTuples k).Obj) S.start (D.tuple .star)).obj d)
      (hv : fibre (v.1.app d (𝟙 d)).indexHom (D.position _) = {S.startPos}),
      ((moduleTuplesToAlgebras k).map _ _).app d v = S.algFace q ∧ ∀ g,
        (SemifreeTuple.genValue (v.1.app d (𝟙 d)) hv g).1 =
          (S.scalars.evalApex d q).toLinearMap
            (φ.toLinearMap (S.startModule.gen g).val) := by
  obtain ⟨v, hv, hvA, hvg⟩ := exists_tupleSimplex_of_hom (X := S.start) (S.card_obj _)
    (D.card_tuple _) S.startPos (D.position _) (S.algFace q)
    (φ ≫ S.scalars.evalApex d q)
  exact ⟨v, hv, Subtype.ext hvA, hvg⟩

/-- The simplex of maps of a map to pairs at an index of cones. -/
noncomputable def coneExt (j : Level.{u} m)
    (b : (Chains (cubeVertex n (⟨0⟩ : Level.{u} (n + 1))) (topVertex n)).obj d)
    (s : (Chains (apex m) (aboveApex m j)).obj d) :
    (sHom (C := (moduleTuples k).Obj) S.start
      (D.tuple (.of ((σ.1 : ComposableArrows P₀ m).obj j.down)))).obj d :=
  (S.exists_coneExt φ σ j b s).choose

/-- The simplex of maps of a map to pairs at the initial object. -/
noncomputable def apexExt (q : (Chains (⟨0⟩ : Level.{u} (n + 1)) ⟨Fin.last (n + 1)⟩).obj d) :
    (sHom (C := (moduleTuples k).Obj) S.start (D.tuple .star)).obj d :=
  (S.exists_apexExt φ q).choose

variable (b : (Chains (cubeVertex n (⟨0⟩ : Level.{u} (n + 1))) (topVertex n)).obj d)
  (s : (Chains (apex m) (aboveApex m j)).obj d)
  (q : (Chains (⟨0⟩ : Level.{u} (n + 1)) ⟨Fin.last (n + 1)⟩).obj d)

/-- The position is alone in the fibre. -/
theorem fibre_coneExt :
    fibre ((S.coneExt φ σ j b s).1.app d (𝟙 d)).indexHom (D.position _) = {S.startPos} :=
  (S.exists_coneExt φ σ j b s).choose_spec.1

omit σ in
/-- The position is alone in the fibre at the initial object. -/
theorem fibre_apexExt :
    fibre ((S.apexExt φ q).1.app d (𝟙 d)).indexHom (D.position _) = {S.startPos} :=
  (S.exists_apexExt φ q).choose_spec.1

/-- The algebra part is the given one. -/
theorem map_coneExt : ((moduleTuplesToAlgebras k).map _ _).app d (S.coneExt φ σ j b s) =
    S.algCone σ j b s :=
  (S.exists_coneExt φ σ j b s).choose_spec.2.1

omit σ in
/-- The algebra part at the initial object is the given one. -/
theorem map_apexExt :
    ((moduleTuplesToAlgebras k).map _ _).app d (S.apexExt φ q) = S.algFace q :=
  (S.exists_apexExt φ q).choose_spec.2.1

/-- The values on the generators are those of the map. -/
theorem genValue_coneExt (g) :
    (SemifreeTuple.genValue ((S.coneExt φ σ j b s).1.app d (𝟙 d)) (S.fibre_coneExt φ σ b s) g).1 =
      (S.scalars.evalCone ⟨m, σ, j, d, b, s⟩).toLinearMap
        (φ.toLinearMap (S.startModule.gen g).val) :=
  (S.exists_coneExt φ σ j b s).choose_spec.2.2 g

omit σ in
/-- The values on the generators at the initial object are those of the map. -/
theorem genValue_apexExt (g) :
    (SemifreeTuple.genValue ((S.apexExt φ q).1.app d (𝟙 d)) (S.fibre_apexExt φ q) g).1 =
      (S.scalars.evalApex d q).toLinearMap
        (φ.toLinearMap (S.startModule.gen g).val) :=
  (S.exists_apexExt φ q).choose_spec.2.2 g

omit σ in
/-- Simplices of maps out of the first level are known from the algebra part and the values on
the generators. -/
theorem ext_of_genValue {p : WithInitial P₀}
    {v v' : (sHom (C := (moduleTuples k).Obj) S.start (D.tuple p)).obj d}
    (hv : fibre (v.1.app d (𝟙 d)).indexHom (D.position p) = {S.startPos})
    (hv' : fibre (v'.1.app d (𝟙 d)).indexHom (D.position p) = {S.startPos})
    (hA : ((moduleTuplesToAlgebras k).map _ _).app d v =
      ((moduleTuplesToAlgebras k).map _ _).app d v')
    (hg : ∀ g, SemifreeTuple.genValue (v.1.app d (𝟙 d)) hv g =
      SemifreeTuple.genValue (v'.1.app d (𝟙 d)) hv' g) : v = v' :=
  Subtype.ext (tupleSimplex_ext_of_genValue (S.card_obj _) (D.card_tuple p) hv hv'
    (congrArg Subtype.val hA) hg)

/-- The pair of the value of a map to pairs on a generator. -/
theorem exists_pair_of_gen (g) : ∃ p : D.pairs (cubeFace.{u} n) (S.startModule.degree g),
    S.scalars.HasValues (φ.toLinearMap (S.startModule.gen g).val) p :=
  ModuleDiagram.exists_pair S.scalars (φ.map_mem (S.startModule.gen g).mem)

/-- The value on a generator is the component of its pair. -/
private theorem genValue_coneExt_eq {g} {p : D.pairs (cubeFace.{u} n) (S.startModule.degree g)}
    (hp : S.scalars.HasValues (φ.toLinearMap (S.startModule.gen g).val) p) :
    SemifreeTuple.genValue ((S.coneExt φ σ j b s).1.app d (𝟙 d)) (S.fibre_coneExt φ σ b s) g =
      p.1.1.1 m σ j d b s :=
  Subtype.ext ((S.genValue_coneExt φ σ b s g).trans (hp.1 ⟨m, σ, j, d, b, s⟩))

omit σ in
/-- The value on a generator at the initial object is the component of its pair. -/
private theorem genValue_apexExt_eq {g} {p : D.pairs (cubeFace.{u} n) (S.startModule.degree g)}
    (hp : S.scalars.HasValues (φ.toLinearMap (S.startModule.gen g).val) p) :
    SemifreeTuple.genValue ((S.apexExt φ q).1.app d (𝟙 d)) (S.fibre_apexExt φ q) g =
      p.1.2 d q :=
  Subtype.ext ((S.genValue_apexExt φ q g).trans (hp.2 d q))

/-- The simplices of a map commute with the simplicial operators. -/
theorem coneExt_map {d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') :
    S.coneExt φ σ j ((Chains _ _).map θ b) ((Chains _ _).map θ s) =
      (sHom _ _).map θ (S.coneExt φ σ j b s) := by
  refine S.ext_of_genValue (S.fibre_coneExt φ σ _ _) (S.fibre_map (S.fibre_coneExt φ σ b s) θ) ?_
    fun g => ?_
  · refine (S.map_coneExt φ σ _ _).trans ((S.algCone_map σ θ b s).trans ?_)
    exact (congrArg _ (S.map_coneExt φ σ b s).symm).trans
      (NatTrans.naturality_apply ((moduleTuplesToAlgebras k).map _ _) θ _).symm
  · obtain ⟨p, hp⟩ := S.exists_pair_of_gen φ g
    refine Eq.trans ?_ (genValue_map (X := S.start) _ θ (S.fibre_coneExt φ σ b s) _ g).symm
    exact (S.genValue_coneExt_eq φ σ _ _ hp).trans ((p.1.1.2.1 m σ j d d' θ b s).trans
      (congrArg _ (S.genValue_coneExt_eq φ σ b s hp).symm))

omit σ in
/-- The simplices of a map at the initial object commute with the simplicial operators. -/
theorem apexExt_map {d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') :
    S.apexExt φ ((Chains _ _).map θ q) = (sHom _ _).map θ (S.apexExt φ q) := by
  refine S.ext_of_genValue (S.fibre_apexExt φ _) (S.fibre_map (S.fibre_apexExt φ q) θ) ?_
    fun g => ?_
  · refine (S.map_apexExt φ _).trans ((S.algFace_map θ q).trans ?_)
    exact (congrArg _ (S.map_apexExt φ q).symm).trans
      (NatTrans.naturality_apply ((moduleTuplesToAlgebras k).map _ _) θ _).symm
  · obtain ⟨p, hp⟩ := S.exists_pair_of_gen φ g
    refine Eq.trans ?_ (genValue_map (X := S.start) _ θ (S.fibre_apexExt φ q) _ g).symm
    exact (S.genValue_apexExt_eq φ _ hp).trans ((p.2.1 d d' θ q).trans
      (congrArg _ (S.genValue_apexExt_eq φ q hp).symm))

/-- The simplices of a map are natural in the chain. -/
theorem coneExt_comap (f : ⦋l⦌ ⟶ ⦋m⦌) (i : Level.{u} l)
    (s : (Chains (apex l) (aboveApex l i)).obj d) :
    S.coneExt φ σ (levelMap f i) b (Chains.push (coneMap f) s) =
      S.coneExt φ (((⊤ : (nerve P₀).Subcomplex) : SSet.{u}).map f.op σ) i b s := by
  refine S.ext_of_genValue (S.fibre_coneExt φ σ _ _) (S.fibre_coneExt φ _ b s) ?_ fun g => ?_
  · exact (S.map_coneExt φ σ _ _).trans
      ((S.algCone_comap σ f i b s).trans (S.map_coneExt φ _ b s).symm)
  · obtain ⟨p, hp⟩ := S.exists_pair_of_gen φ g
    exact (S.genValue_coneExt_eq φ σ _ _ hp).trans ((p.1.1.2.2.1 l m f σ i d b s).trans
      (S.genValue_coneExt_eq φ _ b s hp).symm)

/-- The simplices of a map absorb the chain of the base. -/
theorem coneExt_comp (s : (Chains (apex m) (aboveApex m i)).obj d) (t : (Chains i j).obj d) :
    S.coneExt φ σ j b (Chains.comp s (Chains.push (aboveApex m) t)) = sComp (S.coneExt φ σ i b s)
      ((D.diagram ((σ.1 : ComposableArrows P₀ m) ⋙ WithInitial.incl)).app i j d t) := by
  refine S.ext_of_genValue (p := .of ((σ.1 : ComposableArrows P₀ m).obj j.down))
    (S.fibre_coneExt φ σ b _)
    (S.fibre_sComp ((σ.1 : ComposableArrows P₀ m) ⋙ WithInitial.incl) i j (S.fibre_coneExt φ σ b s)
      t) ?_ fun g => ?_
  · exact (S.map_coneExt φ σ b _).trans ((S.algCone_comp σ b s t).trans
      ((congrArg (fun w => sComp w _) (S.map_coneExt φ σ b s).symm).trans
        (map_app_sComp _ _ _).symm))
  · obtain ⟨p, hp⟩ := S.exists_pair_of_gen φ g
    refine Eq.trans ?_ (SemifreeTuple.genValue_comp _ (S.fibre_coneExt φ σ b s) _
      (D.fibre_levelMor ((σ.1 : ComposableArrows P₀ m) ⋙ WithInitial.incl) i j d t) _ g).symm
    exact (S.genValue_coneExt_eq φ σ _ _ hp).trans ((p.1.1.2.2.2 m σ i j d b s t).trans
      (congrArg _ (S.genValue_coneExt_eq φ σ b s hp).symm))

/-- Through the last level the simplex of a map is the composite with that at the initial object. -/
theorem coneExt_last : S.coneExt φ σ j ((cubeFace n).app d q) s = sComp (S.apexExt φ q)
    ((D.diagram (apexChain (σ.1 : ComposableArrows P₀ m))).app (apex m) (aboveApex m j) d s) := by
  refine S.ext_of_genValue (p := .of ((σ.1 : ComposableArrows P₀ m).obj j.down))
    (S.fibre_coneExt φ σ _ s)
    (S.fibre_sComp (apexChain (σ.1 : ComposableArrows P₀ m)) (apex m) (aboveApex m j)
      (S.fibre_apexExt φ q) s) ?_ fun g => ?_
  · exact (S.map_coneExt φ σ _ s).trans ((S.algCone_last σ q s).trans
      ((congrArg (fun w => sComp w _) (S.map_apexExt φ q).symm).trans
        (map_app_sComp _ _ _).symm))
  · obtain ⟨p, hp⟩ := S.exists_pair_of_gen φ g
    refine Eq.trans ?_ (SemifreeTuple.genValue_comp _ (S.fibre_apexExt φ q) _
      (D.fibre_levelMor (apexChain (σ.1 : ComposableArrows P₀ m)) _ _ d s) _ g).symm
    exact (S.genValue_coneExt_eq φ σ _ _ hp).trans ((p.2.2 m σ j d q s).trans
      (congrArg _ (S.genValue_apexExt_eq φ q hp).symm))

/-- With the values of the family on the corner, a simplex of a map there is that of the family. -/
theorem coneExt_eq_cornerMap (hb : b ∈ (levelCorner n).obj d)
    (h : ∀ g, (S.scalars.evalCone ⟨m, σ, j, d, b, s⟩).toLinearMap
        (φ.toLinearMap (S.startModule.gen g).val) =
      (SemifreeTuple.genValue ((S.cornerMap σ j b hb s).1.app d (𝟙 d))
        (S.fibre_eq (S.cornerMap_ne_none σ hb s)) g).1) :
    S.coneExt φ σ j b s = S.cornerMap σ j b hb s :=
  S.ext_of_genValue (S.fibre_coneExt φ σ b s) _
    ((S.map_coneExt φ σ b s).trans (S.map_cornerMap σ hb s).symm)
    fun g => Subtype.ext ((S.genValue_coneExt φ σ b s g).trans (h g))

omit σ in
/-- With the values of the family on the face, a simplex of a map there is that of the family. -/
theorem apexExt_eq_faceMap (hq : (cubeFace n).app d q ∈ (levelCorner n).obj d)
    (h : ∀ g, (S.scalars.evalApex d q).toLinearMap
        (φ.toLinearMap (S.startModule.gen g).val) =
      (SemifreeTuple.genValue ((S.faceMap q hq).1.app d (𝟙 d))
        (S.fibre_eq (S.faceMap_ne_none hq)) g).1) :
    S.apexExt φ q = S.faceMap q hq :=
  S.ext_of_genValue (S.fibre_apexExt φ q) _
    ((S.map_apexExt φ q).trans (S.map_faceMap hq).symm)
    fun g => Subtype.ext ((S.genValue_apexExt φ q g).trans (h g))

end JoinLiftData

end DerivedGeometry
