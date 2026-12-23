import Canon.Lemmas.DerivedGeometry.DG.TupleHom
import Canon.Lemmas.DerivedGeometry.FlatDescent.PairModule
import Canon.Lemmas.DerivedGeometry.FlatDescent.SingleModuleValues
import Canon.Lemmas.InfinityCat.JoinCorner

/-!
# Families of modules on the faces of a join that end in a diagram

Let a coherent family of single modules on the faces of the join `Δ[n + 1] ⋆ Q` end in a coherent
diagram of modules and let its algebras extend over the join.  The extension of the algebras gives
scalars out of the algebra at the first level to the algebras at all indices of cones and at the
initial object, compatible as pairs are, and the family gives simplices of maps over them on the
corner of the cube of levels and on the face through the last level.

## Main definitions and results

* `DerivedGeometry.JoinLiftData`, with `scalars`, `cornerMap` and `faceMap`.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat InfinityCat.ConeCylinder DerivedGeometry.Koszul
  SimplicialCategory CoherentNerve

namespace DerivedGeometry

/-- The values of a family at equal chains agree. -/
theorem sigma_app_of_eq {C : Type (u + 1)} [Category.{u} C] [SimplicialCategory C]
    {Q : Type (u + 1)} [Category.{u + 1} Q] {A : (nerve Q).Subcomplex} {obj : Q → C}
    (F : CoherentNerve.Family A obj) {r : ℕ} {x y : A.obj (op ⦋r⦌)} (h : x.1 = y.1)
    (i j : Level.{u} r) (d : SimplexCategoryᵒᵖ) (s : (Chains i j).obj d) :
    (⟨_, _, F.app x i j d s⟩ : Σ X Y : C, (sHom X Y).obj d) = ⟨_, _, F.app y i j d s⟩ := by
  obtain rfl := Subtype.ext h
  rfl

/-- The values of a family at equal chains of paths agree. -/
theorem sigma_app_of_sigma_eq {C : Type (u + 1)} [Category.{u} C] [SimplicialCategory C]
    {Q : Type (u + 1)} [Category.{u + 1} Q] {A : (nerve Q).Subcomplex} {obj : Q → C}
    (F : CoherentNerve.Family A obj) {r : ℕ} (x : A.obj (op ⦋r⦌)) {d : SimplexCategoryᵒᵖ}
    {a b a' b' : Level.{u} r} {s : (Chains a b).obj d} {s' : (Chains a' b').obj d}
    (h : (⟨a, b, s⟩ : Σ a b : Level.{u} r, (Chains a b).obj d) = ⟨a', b', s'⟩) :
    (⟨_, _, F.app x a b d s⟩ : Σ X Y : C, (sHom X Y).obj d) = ⟨_, _, F.app x a' b' d s'⟩ :=
  congrArg (fun p : Σ a b : Level.{u} r, (Chains a b).obj d =>
    (⟨_, _, F.app x p.1 p.2.1 d p.2.2⟩ : Σ X Y : C, (sHom X Y).obj d)) h

/-- A cone at the last level is one of the faces. -/
theorem lastSlice_mem_joinFaces {Q : Type (u + 1)} [Category.{u + 1} Q] {n r : ℕ}
    (y : ComposableArrows (WithInitial Q) r) :
    (lastSlice Q (n + 1)).app (op ⦋r⦌) y ∈ (joinFaces Q n).obj (op ⦋r⦌) :=
  ⟨⟨0, fun _ h => Nat.succ_ne_zero n (congrArg (fun p => p.2.val) h)⟩, fun _ _ => rfl⟩

variable {k : Type u} [CommRing k] {Q : Type (u + 1)} [Category.{u + 1} Q]
  {P₀ : Type u} [Category.{u} P₀]

/-- A family of single modules on the faces of a join that ends in a diagram, with an extension of
its algebras over the join. -/
structure JoinLiftData (u' : P₀ ⥤ Q) (D : ModuleDiagram k (WithInitial P₀)) (n : ℕ) where
  /-- The objects. -/
  obj : WithInitial Q × Fin (n + 2) → (moduleTuples k).Obj
  /-- They are single modules. -/
  card_obj : ∀ p, (show SemifreeTuple k from obj p).index.card = 1
  /-- The family. -/
  fam : CoherentNerve.Family (joinFaces Q n) obj
  /-- Its values keep the position. -/
  fam_ne_none : ∀ {r : ℕ} (x : (joinFaces Q n).obj (op ⦋r⦌)) i j d s, ∀ a,
    ((fam.app x i j d s).1.app d (𝟙 d)).indexHom a ≠ none
  /-- The algebras on the join. -/
  alg : CoherentNerve.Family (join Q (n + 1)) fun p => (moduleTuplesToAlgebras k).obj (obj p)
  /-- They extend those of the family. -/
  map_fam : ∀ {r : ℕ} (x : (joinFaces Q n).obj (op ⦋r⦌)) i j d s,
    ((moduleTuplesToAlgebras k).map _ _).app d (fam.app x i j d s) =
      alg.app ⟨x.1, x.2.2⟩ i j d s
  /-- At the last level the family is the diagram. -/
  fam_lastSlice : ∀ {r : ℕ} (y : ComposableArrows (WithInitial P₀) r) i j d s,
    (⟨_, _, fam.app ⟨_, lastSlice_mem_joinFaces (y ⋙ WithInitial.map u')⟩ i j d s⟩ :
      Σ X Y : (moduleTuples k).Obj, (sHom X Y).obj d) = ⟨_, _, (D.diagram y).app i j d s⟩

namespace JoinLiftData

variable {u' : P₀ ⥤ Q} {D : ModuleDiagram k (WithInitial P₀)} {n m l : ℕ}
  (S : JoinLiftData u' D n)

/-- The objects at the last level are those of the diagram. -/
theorem obj_last (p : WithInitial P₀) :
    S.obj ((WithInitial.map u').obj p, Fin.last (n + 1)) = D.tuple p :=
  congrArg Sigma.fst (S.fam_lastSlice (ComposableArrows.mk₀ p) ⟨0⟩ ⟨0⟩ (op ⦋0⦌) (Chains.id _ _))

/-- The tuple at the first level. -/
abbrev start : SemifreeTuple k :=
  S.obj (.star, 0)

/-- The position of the module at the first level. -/
noncomputable def startPos : Fin S.start.index.card :=
  Fin.cast (S.card_obj _).symm 0

/-- A simplex of maps out of the first level that keeps the position has it alone in the fibre. -/
theorem fibre_eq {p : WithInitial P₀} {d : SimplexCategoryᵒᵖ}
    {v : (sHom (C := (moduleTuples k).Obj) S.start (D.tuple p)).obj d}
    (hv : ∀ a, (v.1.app d (𝟙 d)).indexHom a ≠ none) :
    fibre (v.1.app d (𝟙 d)).indexHom (D.position p) = {S.startPos} :=
  fibre_eq_singleton_of_ne_none (S.card_obj _) (D.card_tuple p) hv _ _

/-- A simplex of maps out of the first level with the position alone in the fibre keeps it. -/
theorem indexHom_ne_none_of_fibre {p : WithInitial P₀} {d : SimplexCategoryᵒᵖ}
    {v : (sHom (C := (moduleTuples k).Obj) S.start (D.tuple p)).obj d}
    (hv : fibre (v.1.app d (𝟙 d)).indexHom (D.position p) = {S.startPos})
    (a : Fin S.start.index.card) : (v.1.app d (𝟙 d)).indexHom a ≠ none := by
  obtain rfl : a = S.startPos := Fin.ext (by
    have h₁ : S.start.index.card = 1 := S.card_obj _
    have h₂ : a.val < S.start.index.card := a.isLt
    have h₃ : S.startPos.val = 0 := rfl
    omega)
  rw [mem_fibre.1 (hv.symm ▸ Finset.mem_singleton_self _ :
    S.startPos ∈ fibre (v.1.app d (𝟙 d)).indexHom (D.position p))]
  exact Option.some_ne_none _

/-- The scalars of a simplex of maps of algebras out of the first level. -/
noncomputable abbrev scalarsOf {Y : SemifreeTuple k} {d : SimplexCategoryᵒᵖ}
    (v : (sHom ((moduleTuplesToAlgebras k).obj S.start)
      ((moduleTuplesToAlgebras k).obj Y)).obj d) :
    S.start.alg.1.obj ⟶ (Y.level d).alg.obj :=
  SemifreeTuple.scalarsHom (X := S.start) (Z := Y.level d) (v.1.app d (𝟙 d))

/-- A chain of `P₀`, in `Q`. -/
abbrev transfer (u' : P₀ ⥤ Q) (σ : (⊤ : (nerve P₀).Subcomplex).obj (op ⦋m⦌)) :
    ComposableArrows Q m :=
  (σ.1 : ComposableArrows P₀ m) ⋙ u'

/-- A chain at the last level is a cone at the last level. -/
theorem baseChain_transfer (σ : (⊤ : (nerve P₀).Subcomplex).obj (op ⦋m⦌)) :
    baseChain n (transfer u' σ) = (lastSlice Q (n + 1)).app (op ⦋m⦌)
      (((σ.1 : ComposableArrows P₀ m) ⋙ WithInitial.incl) ⋙ WithInitial.map u') :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The cone on a chain at the last level is that on the chain. -/
theorem lastCone_transfer (σ : (⊤ : (nerve P₀).Subcomplex).obj (op ⦋m⦌)) :
    lastCone n (transfer u' σ) = (lastSlice Q (n + 1)).app (op ⦋m + 1⦌)
      (apexChain (σ.1 : ComposableArrows P₀ m) ⋙ WithInitial.map u') := by
  refine CategoryTheory.Functor.ext (fun a => Prod.ext ?_ rfl) fun a b f => ?_
  · induction a using Fin.cases with
    | zero => rfl
    | succ a => rfl
  · refine Prod.ext ?_ (Subsingleton.elim _ _)
    induction a using Fin.cases with
    | zero => exact WithInitial.starInitial.hom_ext _ _
    | succ a =>
      induction b using Fin.cases with
      | zero => exact absurd (le_antisymm (leOfHom f) (Fin.zero_le _)) (Fin.succ_ne_zero a)
      | succ b => exact ((Category.id_comp _).trans (Category.comp_id _)).symm

variable (σ : (⊤ : (nerve P₀).Subcomplex).obj (op ⦋m⦌)) {i j : Level.{u} m} {d : SimplexCategoryᵒᵖ}

/-- The family on a chain at the last level is the diagram. -/
theorem fam_baseChain (t : (Chains i j).obj d) :
    (⟨_, _, S.fam.app ⟨baseChain n (transfer u' σ), baseChain_mem _⟩ i j d t⟩ :
      Σ X Y : (moduleTuples k).Obj, (sHom X Y).obj d) =
        ⟨_, _, (D.diagram ((σ.1 : ComposableArrows P₀ m) ⋙ WithInitial.incl)).app i j d t⟩ :=
  (sigma_app_of_eq S.fam (y := ⟨_, lastSlice_mem_joinFaces _⟩) (baseChain_transfer σ) i j d t).trans
    (S.fam_lastSlice _ i j d t)

/-- The family on the cone on a chain at the last level is the diagram. -/
theorem fam_lastCone (t : (Chains (apex m) (aboveApex m j)).obj d) :
    (⟨_, _, S.fam.app ⟨lastCone n (transfer u' σ), lastCone_mem _⟩ (apex m) (aboveApex m j) d t⟩ :
      Σ X Y : (moduleTuples k).Obj, (sHom X Y).obj d) =
        ⟨_, _, (D.diagram (apexChain (σ.1 : ComposableArrows P₀ m))).app (apex m) (aboveApex m j)
          d t⟩ :=
  (sigma_app_of_eq S.fam (y := ⟨_, lastSlice_mem_joinFaces _⟩) (lastCone_transfer σ) _ _ d t).trans
    (S.fam_lastSlice _ _ _ d t)

/-- The algebra part at an index of cones. -/
noncomputable def algCone (j : Level.{u} m)
    (b : (Chains (cubeVertex n (⟨0⟩ : Level.{u} (n + 1))) (topVertex n)).obj d)
    (s : (Chains (apex m) (aboveApex m j)).obj d) :
    (sHom ((moduleTuplesToAlgebras k).obj S.start) ((moduleTuplesToAlgebras k).obj
      (D.tuple (.of ((σ.1 : ComposableArrows P₀ m).obj j.down))))).obj d :=
  sCast (congrArg (moduleTuplesToAlgebras k).obj
      (congrArg S.obj (joinChain_obj_levelVertex (transfer u' σ) (⟨0⟩ : Level.{u} (n + 1)))))
    (congrArg (moduleTuplesToAlgebras k).obj
      ((congrArg S.obj (joinChain_obj_baseVertex (transfer u' σ) j)).trans (S.obj_last (.of _))))
    (S.alg.app ⟨joinChain n (transfer u' σ), joinChain_mem _⟩ _ _ d (glue b s))

/-- The algebra part at the initial object. -/
noncomputable def algFace (q : (Chains (⟨0⟩ : Level.{u} (n + 1)) ⟨Fin.last (n + 1)⟩).obj d) :
    (sHom ((moduleTuplesToAlgebras k).obj S.start)
      ((moduleTuplesToAlgebras k).obj (D.tuple .star))).obj d :=
  sCast rfl (congrArg (moduleTuplesToAlgebras k).obj (S.obj_last .star))
    (S.alg.app ⟨starChain Q n, starChain_mem⟩ ⟨0⟩ ⟨Fin.last (n + 1)⟩ d q)

/-- The algebra parts commute with the simplicial operators. -/
theorem algCone_map {d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (b : (Chains (cubeVertex n (⟨0⟩ : Level.{u} (n + 1))) (topVertex n)).obj d)
    (s : (Chains (apex m) (aboveApex m j)).obj d) :
    S.algCone σ j ((Chains _ _).map θ b) ((Chains _ _).map θ s) =
      (sHom _ _).map θ (S.algCone σ j b s) := by
  refine (congrArg (sCast _ _) ?_).trans (sCast_map _ _ θ _).symm
  exact (congrArg _ (glue_map b s θ)).trans (S.alg.app_map _ _ _ θ (glue b s))

/-- The algebra part at the initial object commutes with the simplicial operators. -/
theorem algFace_map {d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (q : (Chains (⟨0⟩ : Level.{u} (n + 1)) ⟨Fin.last (n + 1)⟩).obj d) :
    S.algFace ((Chains _ _).map θ q) = (sHom _ _).map θ (S.algFace q) :=
  (congrArg (sCast _ _) (S.alg.app_map ⟨starChain Q n, starChain_mem⟩ _ _ θ q)).trans
    (sCast_map _ _ θ _).symm

/-- The algebra parts are natural in the chain. -/
theorem algCone_comap (f : ⦋l⦌ ⟶ ⦋m⦌) (i : Level.{u} l)
    (b : (Chains (cubeVertex n (⟨0⟩ : Level.{u} (n + 1))) (topVertex n)).obj d)
    (s : (Chains (apex l) (aboveApex l i)).obj d) :
    S.algCone σ (levelMap f i) b (Chains.push (coneMap f) s) =
      S.algCone (((⊤ : (nerve P₀).Subcomplex) : SSet.{u}).map f.op σ) i b s := by
  apply eq_of_sigma_eq
  refine (mk_sCast _ _ _).trans (Eq.trans ?_ (mk_sCast _ _ _).symm)
  refine (sigma_app_of_sigma_eq S.alg ⟨joinChain n (transfer u' σ), joinChain_mem _⟩
    (sigma_push_joinMap_glue b s f).symm).trans ?_
  refine (congrArg (fun p => (⟨_, _, p⟩ : Σ X Y : (semifreeAlgebras k).Obj, (sHom X Y).obj d))
    (S.alg.app_face (joinMap n f) ⟨joinChain n (transfer u' σ), joinChain_mem _⟩ _ _ d
      (glue b s))).trans ?_
  refine sigma_app_of_eq S.alg (x := (join Q (n + 1) : SSet).map (joinMap n f).op ⟨joinChain n
    (transfer u' σ), joinChain_mem _⟩)
    (y := ⟨joinChain n (transfer u' (((⊤ : (nerve P₀).Subcomplex) : SSet.{u}).map f.op σ)),
      joinChain_mem _⟩) ?_
    (levelVertex n l ⟨0⟩) (baseVertex n l i) d (glue b s)
  exact joinChain_whiskerLeft (transfer u' σ) f

/-- The algebra parts absorb the chain of the base. -/
theorem algCone_comp (b : (Chains (cubeVertex n (⟨0⟩ : Level.{u} (n + 1))) (topVertex n)).obj d)
    (s : (Chains (apex m) (aboveApex m i)).obj d) (t : (Chains i j).obj d) :
    S.algCone σ j b (Chains.comp s (Chains.push (aboveApex m) t)) = sComp (S.algCone σ i b s)
      (((moduleTuplesToAlgebras k).map _ _).app d
        ((D.diagram ((σ.1 : ComposableArrows P₀ m) ⋙ WithInitial.incl)).app i j d t)) := by
  apply eq_of_sigma_eq
  refine (mk_sCast _ _ _).trans ?_
  refine (congrArg (fun p => (⟨_, _, p⟩ : Σ X Y : (semifreeAlgebras k).Obj, (sHom X Y).obj d))
    ((congrArg _ (glue_comp_base b s t)).trans
      (S.alg.app_comp ⟨joinChain n (transfer u' σ), joinChain_mem _⟩ _ _ _ d _ _))).trans ?_
  refine sigma_sComp_congr (mk_sCast _ _ _).symm ?_
  refine (congrArg (fun p => (⟨_, _, p⟩ : Σ X Y : (semifreeAlgebras k).Obj, (sHom X Y).obj d))
    (S.alg.app_face (baseIncl n m) ⟨joinChain n (transfer u' σ), joinChain_mem _⟩ i j d t)).trans ?_
  refine (sigma_app_of_eq S.alg (x := (join Q (n + 1) : SSet).map (baseIncl n m).op ⟨joinChain n
    (transfer u' σ), joinChain_mem _⟩)
    (y := ⟨baseChain n (transfer u' σ), (baseChain_mem _).2⟩)
    ?_ i j d t).trans ?_
  · exact joinChain_baseIncl (transfer u' σ)
  refine (congrArg (fun p => (⟨_, _, p⟩ : Σ X Y : (semifreeAlgebras k).Obj, (sHom X Y).obj d))
    (S.map_fam ⟨baseChain n (transfer u' σ), baseChain_mem _⟩ i j d t)).symm.trans ?_
  exact sigma_map_app_congr (moduleTuplesToAlgebras k) (S.fam_baseChain σ t)

/-- Through the last level the algebra part is the composite with that at the initial object. -/
theorem algCone_last (q : (Chains (⟨0⟩ : Level.{u} (n + 1)) ⟨Fin.last (n + 1)⟩).obj d)
    (s : (Chains (apex m) (aboveApex m j)).obj d) :
    S.algCone σ j ((cubeFace n).app d q) s = sComp (S.algFace q)
      (((moduleTuplesToAlgebras k).map _ _).app d
        ((D.diagram (apexChain (σ.1 : ComposableArrows P₀ m))).app (apex m) (aboveApex m j) d s))
          := by
  apply eq_of_sigma_eq
  refine (mk_sCast _ _ _).trans ?_
  refine (congrArg (fun p => (⟨_, _, p⟩ : Σ X Y : (semifreeAlgebras k).Obj, (sHom X Y).obj d))
    ((congrArg _ (glue_comp_level s q _ : glue ((cubeFace n).app d q) s = _)).trans
      (S.alg.app_comp ⟨joinChain n (transfer u' σ), joinChain_mem _⟩ _ _ _ d _ _))).trans ?_
  refine sigma_sComp_congr ?_ ?_
  · refine Eq.trans ?_ (mk_sCast _ _ _).symm
    refine (congrArg (fun p => (⟨_, _, p⟩ : Σ X Y : (semifreeAlgebras k).Obj, (sHom X Y).obj d))
      (S.alg.app_face (levelsIncl n m) ⟨joinChain n (transfer u' σ), joinChain_mem _⟩ _ _ d
        q)).trans ?_
    refine sigma_app_of_eq S.alg (x := (join Q (n + 1) : SSet).map (levelsIncl n m).op ⟨joinChain n
      (transfer u' σ), joinChain_mem _⟩)
      (y := ⟨starChain Q n, starChain_mem⟩) ?_ ⟨0⟩ ⟨Fin.last (n + 1)⟩ d q
    exact joinChain_levelsIncl (transfer u' σ)
  · refine (sigma_app_of_sigma_eq S.alg ⟨joinChain n (transfer u' σ), joinChain_mem _⟩
      (sigma_glue_last s (Chains.edge _ _ _ d)).symm).trans ?_
    refine (congrArg (fun p => (⟨_, _, p⟩ : Σ X Y : (semifreeAlgebras k).Obj, (sHom X Y).obj d))
      (S.alg.app_face (coneIncl n m) ⟨joinChain n (transfer u' σ), joinChain_mem _⟩ _ _ d s)).trans
        ?_
    refine (sigma_app_of_eq S.alg (x := (join Q (n + 1) : SSet).map (coneIncl n m).op ⟨joinChain n
      (transfer u' σ), joinChain_mem _⟩)
      (y := ⟨lastCone n (transfer u' σ), (lastCone_mem _).2⟩)
      ?_ (apex m) (aboveApex m j) d s).trans ?_
    · exact joinChain_coneIncl (transfer u' σ)
    refine (congrArg (fun p => (⟨_, _, p⟩ : Σ X Y : (semifreeAlgebras k).Obj, (sHom X Y).obj d))
      (S.map_fam ⟨lastCone n (transfer u' σ), lastCone_mem _⟩ _ _ d s)).symm.trans ?_
    exact sigma_map_app_congr (moduleTuplesToAlgebras k) (S.fam_lastCone σ s)

omit σ in
/-- The scalars at the indices of pairs. -/
noncomputable def scalars : D.PairScalars (cubeFace.{u} n) S.start.alg.1.obj where
  cone i := S.scalarsOf (S.algCone i.σ i.j i.b i.s)
  apex _ q := S.scalarsOf (S.algFace q)
  cone_map i _ θ := (congrArg S.scalarsOf (S.algCone_map i.σ θ i.b i.s)).trans
    (scalarsHom_map (X := S.start) _ θ)
  cone_comap f σ j _ b s := congrArg S.scalarsOf (S.algCone_comap σ f j b s)
  cone_comp σ _ _ _ b s t := congrArg S.scalarsOf (S.algCone_comp σ b s t)
  apex_map θ q := (congrArg S.scalarsOf (S.algFace_map θ q)).trans
    (scalarsHom_map (X := S.start) _ θ)
  compat σ _ _ q s := congrArg S.scalarsOf (S.algCone_last σ q s)

/-- The simplex of maps of the family on the corner. -/
noncomputable def cornerMap (j : Level.{u} m)
    (b : (Chains (cubeVertex n (⟨0⟩ : Level.{u} (n + 1))) (topVertex n)).obj d)
    (hb : b ∈ (levelCorner n).obj d) (s : (Chains (apex m) (aboveApex m j)).obj d) :
    (sHom (C := (moduleTuples k).Obj) S.start
      (D.tuple (.of ((σ.1 : ComposableArrows P₀ m).obj j.down)))).obj d :=
  sCast rfl (S.obj_last (.of _)) (cornerValue S.fam (transfer u' σ) j b hb s)

/-- The simplex of maps of the family on the face through the last level. -/
noncomputable def faceMap (q : (Chains (⟨0⟩ : Level.{u} (n + 1)) ⟨Fin.last (n + 1)⟩).obj d)
    (hq : (cubeFace n).app d q ∈ (levelCorner n).obj d) :
    (sHom (C := (moduleTuples k).Obj) S.start (D.tuple .star)).obj d :=
  sCast rfl (S.obj_last .star) (faceValue S.fam q hq)

variable {b : (Chains (cubeVertex n (⟨0⟩ : Level.{u} (n + 1))) (topVertex n)).obj d}
  {q : (Chains (⟨0⟩ : Level.{u} (n + 1)) ⟨Fin.last (n + 1)⟩).obj d}
  (hb : b ∈ (levelCorner n).obj d) (hq : (cubeFace n).app d q ∈ (levelCorner n).obj d)
  (s : (Chains (apex m) (aboveApex m j)).obj d)

/-- The simplices on the corner keep the position. -/
theorem cornerMap_ne_none : ∀ a, ((S.cornerMap σ j b hb s).1.app d (𝟙 d)).indexHom a ≠ none :=
  indexHom_sCast_ne_none _ _ _
    (indexHom_sCast_ne_none _ _ _ (indexHom_splitValue_ne_none S.fam S.fam_ne_none _ _))

omit σ in
/-- The simplices on the face keep the position. -/
theorem faceMap_ne_none : ∀ a, ((S.faceMap q hq).1.app d (𝟙 d)).indexHom a ≠ none :=
  indexHom_sCast_ne_none _ _ _
    (indexHom_splitValue_ne_none S.fam S.fam_ne_none (x := starChain Q n) q (isSplit_face hq))

/-- The simplices on the corner lie over the algebra parts. -/
theorem map_cornerMap : ((moduleTuplesToAlgebras k).map _ _).app d (S.cornerMap σ j b hb s) =
    S.algCone σ j b s := by
  apply eq_of_sigma_eq
  refine (sigma_map_app_congr _ ((mk_sCast _ _ _).trans (mk_sCast _ _ _))).trans
    (Eq.trans ?_ (mk_sCast _ _ _).symm)
  exact congrArg (fun p => (⟨_, _, p⟩ : Σ X Y : (semifreeAlgebras k).Obj, (sHom X Y).obj d))
    (S.fam.map_app_splitValue _ S.alg inf_le_right S.map_fam (joinChain_mem _) _ _)

omit σ in
/-- The simplices on the face lie over the algebra part. -/
theorem map_faceMap :
    ((moduleTuplesToAlgebras k).map _ _).app d (S.faceMap q hq) = S.algFace q := by
  apply eq_of_sigma_eq
  refine (sigma_map_app_congr _ (mk_sCast _ _ _)).trans (Eq.trans ?_ (mk_sCast _ _ _).symm)
  exact congrArg (fun p => (⟨_, _, p⟩ : Σ X Y : (semifreeAlgebras k).Obj, (sHom X Y).obj d))
    (S.fam.map_app_splitValue _ S.alg inf_le_right S.map_fam starChain_mem _ _)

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
        ((D.diagram ((σ.1 : ComposableArrows P₀ m) ⋙ WithInitial.incl)).app i j d t) := by
  apply eq_of_sigma_eq
  refine (mk_sCast _ _ _).trans ?_
  rw [cornerValue_comp]
  exact sigma_sComp_congr (mk_sCast _ _ _).symm (S.fam_baseChain σ t)

/-- Through the last level the simplex on the corner is the composite with that on the face. -/
theorem cornerMap_last : S.cornerMap σ j ((cubeFace n).app d q) hq s = sComp (S.faceMap q hq)
    ((D.diagram (apexChain (σ.1 : ComposableArrows P₀ m))).app (apex m) (aboveApex m j) d s) := by
  apply eq_of_sigma_eq
  refine (mk_sCast _ _ _).trans ?_
  rw [cornerValue_cubeFace]
  exact sigma_sComp_congr (mk_sCast _ _ _).symm (S.fam_lastCone σ s)

end JoinLiftData

end DerivedGeometry
