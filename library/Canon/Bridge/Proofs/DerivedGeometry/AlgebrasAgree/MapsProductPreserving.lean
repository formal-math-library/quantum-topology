import Canon.Bridge.Proofs.DerivedGeometry.ModuleComplexCoproducts
import Canon.Bridge.Proofs.InfinityCat.Presheaves.LocallySmallYoneda
import Canon.Bridge.Proofs.InfinityCat.Representability.Representable
import Canon.Bridge.Proofs.InfinityCat.UniversalArrowCoproducts
import Canon.Lemmas.DerivedGeometry.AlgebraDiagram.PolynomialMaps
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ProductHomotopyCategory

/-!
# Maps out of polynomial algebra objects preserve finite products

A direct sum of free modules is a coproduct of connective complexes.  So, if polynomial algebra
objects are free on their variables, the algebra object of a polynomial algebra on the union of
finitely many sets of variables is the coproduct of those of the summands, and the maps out of
polynomial algebra objects into an algebra object form an animated algebra.

See more: Lurie, *Spectral algebraic geometry*, Construction 25.1.1.1 and Proposition 25.1.2.2.

## Main results

* `DerivedGeometry.existsUnique_constCls_moduleComplexes`
* `DerivedGeometry.exists_isColimitCocone_polynomialObject`
* `DerivedGeometry.isProductPreservingAlgebra_polynomialMaps`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat MonoidalCategory
  CartesianMonoidalCategory Limits
open InfinityCat.DiscreteDiagram (sset IsHomotopyProduct)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

/-- Families of arrows out of the complex of a direct sum of modules are tuples of families out of
the complexes of the summands. -/
theorem existsUnique_constCls_moduleComplexes {J : Type} {P : J → ModuleCat.{u} k}
    {Q : ModuleCat.{u} k} (c : ∀ j, P j ⟶ Q) (hc : IsColimit (Cofan.mk Q c))
    [Quasicategory (InfinityCat.underlying (connectiveVectProj k) : SSet.{u + 1})]
    (N : SSet.{u + 1}) {z : (InfinityCat.underlying (connectiveVectProj k) : SSet.{u + 1}) _⦋0⦌}
    (v : ∀ s : ULift.{u + 1} J, Truncated.HomotopyCategory.mk (V := (truncation 2).obj
          (SimplicialCategory.sHom N
            (InfinityCat.underlying (connectiveVectProj k) : SSet.{u + 1})))
        (MapEdge.mapVertex (SSet.const
          ((moduleComplexes k).app (op ⦋0⦌) (nerveEquiv.symm (P s.down))))) ⟶
      Truncated.HomotopyCategory.mk (MapEdge.mapVertex (SSet.const z))) :
    ∃! m, ∀ s, constCls N ((nerve.edgeMk (c s.down)).map (moduleComplexes k)) ≫ m = v s := by
  let L := InducedCategory (Discrete J) fun l : ULift.{u + 1} J => Discrete.mk l.down
  have hL : ∀ {a b : L} (f : a ⟶ b), ∃ h : a = b, f = eqToHom h := fun {a b} f =>
    ⟨ULift.ext _ _ (Discrete.eq_of_hom f.hom),
      InducedCategory.Hom.ext (Subsingleton.elim _ _)⟩
  have : Small.{u} L := inferInstanceAs (Small.{u} (ULift.{u + 1} J))
  let F : L ⥤ ModuleCat.{u} k := inducedFunctor _ ⋙ Discrete.functor P
  let t : F ⟶ (Functor.const L).obj Q :=
    { app := fun l => c l.down
      naturality := fun a b f => by
        obtain ⟨rfl, rfl⟩ := hL f
        simp }
  have ht : IsColimit (Cocone.mk Q t) :=
    { desc := fun s => Cofan.IsColimit.desc hc fun j => s.ι.app ⟨j⟩
      fac := fun s l => Cofan.IsColimit.fac hc (fun j => s.ι.app ⟨j⟩) l.down
      uniq := fun s m hm => Cofan.IsColimit.hom_ext hc _ _ fun j =>
        (hm ⟨j⟩).trans (Cofan.IsColimit.fac hc (fun j => s.ι.app ⟨j⟩) j).symm }
  obtain ⟨e, he⟩ := exists_iso_sset_nerve hL
  have h₀ : ∀ s : (sset (ULift.{u + 1} J)) _⦋0⦌,
      (ι₀ ≫ (e.hom ▷ Δ[1]) ≫ transformationHomotopy (moduleComplexes k) t).app (op ⦋0⦌) s =
        (moduleComplexes k).app (op ⦋0⦌) (nerveEquiv.symm (P s.down)) := fun s => by
    rw [ι₀_comp_assoc, ι₀_transformationHomotopy]
    change (moduleComplexes k).app _ ((diagramChains F).app _ (e.hom.app _ s)) = _
    rw [he]
    exact congrArg ((moduleComplexes k).app _) (ComposableArrows.ext₀ rfl)
  refine existsUnique_constCls_comp
    ((isColimitCocone_moduleComplexes_of_discrete hL t ht).iso_comp e)
    (fun s => (nerve.edgeMk (c s.down)).map (moduleComplexes k)) h₀ (fun s => ?_) N v
  refine Eq.trans ?_ (lift_const_transformationHomotopy (moduleComplexes k) t s)
  change SSet.yonedaEquiv (lift (SSet.const s) (𝟙 Δ[1]) ≫ (e.hom ▷ Δ[1]) ≫
    transformationHomotopy (moduleComplexes k) t) = _
  rw [lift_whiskerRight_assoc, const_comp, he]

omit [CharZero k] in
/-- Edges that map to edges with product images have product images. -/
theorem isHomotopyProduct_map_comp {A B C : SSet.{u + 1}} {S : Type (u + 1)} {φ : A ⟶ B}
    {F : B ⟶ C} {a : A _⦋0⦌} {b : S → A _⦋0⦌} {a' : B _⦋0⦌} {b' : S → B _⦋0⦌}
    {e : ∀ s, SSet.Edge a (b s)} {e' : ∀ s, SSet.Edge a' (b' s)}
    (h : IsHomotopyProduct fun s => (e' s).map F) (ha : φ.app _ a = a')
    (hb : ∀ s, φ.app _ (b s) = b' s) (he : ∀ s, φ.app _ (e s).edge = (e' s).edge) :
    IsHomotopyProduct fun s => (e s).map (φ ≫ F) :=
  h.congr (congrArg (F.app (op ⦋0⦌)) ha) (fun s => congrArg (F.app (op ⦋0⦌)) (hb s))
    fun s => congrArg (F.app (op ⦋1⦌)) (he s)

variable [Quasicategory (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1})]
  [Quasicategory (InfinityCat.underlying (connectiveVectProj k) : SSet.{u + 1})]
  {Y : (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1}) ⟶
    SSet.presheaves.{u} (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1})}

/-- A map of polynomial algebras, as an edge of algebra objects. -/
def polynomialEdge {R T : PolynomialAlgebraCat k} (i : R ⟶ T) :
    SSet.Edge (polynomialObject R) (polynomialObject T) :=
  (nerve.edgeMk ((polynomialToCommAlg k).map i)).map (toAlgebraObjects k)

omit [Quasicategory (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1})]
  [Quasicategory (InfinityCat.underlying (connectiveVectProj k) : SSet.{u + 1})] in
/-- The source at a map of polynomial algebras is its edge, turned round. -/
theorem polynomialSources_opEdge {R T : PolynomialAlgebraCat k} (i : R ⟶ T) :
    (polynomialSources k).app (op ⦋1⦌) (opEdge i) = (oppositeEdge (polynomialEdge i)).edge := by
  refine congrArg SSet.opObjEquiv.symm (congrArg ((toAlgebraObjects k).app (op ⦋1⦌)) ?_)
  exact ComposableArrows.ext₁ rfl rfl (by simp; rfl)

omit [CharZero k] [Quasicategory (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1})]
  [Quasicategory (InfinityCat.underlying (connectiveVectProj k) : SSet.{u + 1})] in
/-- Two composites with a common value, after renaming ends. -/
theorem homotopyHom_comp_ofEq {C : SSet.{u + 1}} [Quasicategory C] {v v' w w' q q' : C _⦋0⦌}
    {a : SSet.Edge v v'} {f : SSet.Edge v' w'} {g : SSet.Edge v q} {n : SSet.Edge q w'}
    {d : SSet.Edge v w'} (s₁ : SSet.Edge.CompStruct a f d) (s₂ : SSet.Edge.CompStruct g n d)
    (hw : w' = w) (hq : q = q') {n' : SSet.Edge q' w} (hn : n'.edge = n.edge) :
    homotopyHom a ≫ homotopyHom (f.ofEq rfl hw) =
      homotopyHom (g.ofEq rfl hq) ≫ homotopyHom n' := by
  subst hw hq
  obtain rfl : n' = n := SSet.Edge.ext hn
  exact ((TwoCells.nonempty_compStruct_iff a f d).1 ⟨s₁⟩).trans
    ((TwoCells.nonempty_compStruct_iff g n' d).1 ⟨s₂⟩).symm

variable {J : Type} {T : PolynomialAlgebraCat k} {R : J → PolynomialAlgebraCat k}

omit [Quasicategory (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1})] in
/-- Maps of modules of variables under a map of polynomial algebras are compatible with the edges
of the variables. -/
theorem homotopyHom_comp_variablesEdge {S : PolynomialAlgebraCat k} (i : S ⟶ T)
    (c : variablesModule S ⟶ variablesModule T)
    (hic : c ≫ variablesMap T =
      variablesMap S ≫ (algebraToModule k).map ((polynomialToCommAlg k).map i)) :
    homotopyHom ((nerve.edgeMk c).map (moduleComplexes k)) ≫ homotopyHom (variablesEdge T) =
      homotopyHom (variablesEdge S) ≫ homotopyHom
        ((polynomialEdge i).map (commutativeAlgebraForget (connectiveVectProj k))) := by
  let g : variablesModule S ⟶ ModuleCat.of k T.Ring := c ≫ variablesMap T
  obtain ⟨a⟩ := (nerve.nonempty_compStruct_iff c (variablesMap T) g).2 rfl
  obtain ⟨b⟩ := (nerve.nonempty_compStruct_iff (variablesMap S)
    ((algebraToModule k).map ((polynomialToCommAlg k).map i)) g).2 hic.symm
  have hedge : ((polynomialEdge i).map (commutativeAlgebraForget (connectiveVectProj k))).edge =
      ((nerve.edgeMk ((algebraToModule k).map ((polynomialToCommAlg k).map i))).map
        (moduleComplexes k)).edge := by
    refine (congrArg (fun φ => φ.app (op ⦋1⦌) (nerve.edgeMk
      ((polynomialToCommAlg k).map i)).edge) (toAlgebraObjects_forget k)).trans ?_
    exact congrArg ((moduleComplexes k).app (op ⦋1⦌)) (nerveMap_app_mk₁ (algebraToModule k) _)
  exact homotopyHom_comp_ofEq (a.map (moduleComplexes k)) (b.map (moduleComplexes k))
    (forget_polynomialObject T).symm (forget_polynomialObject S).symm hedge

variable (hfree : ∀ R : PolynomialAlgebraCat k,
    IsUniversalArrow (commutativeAlgebraForget (connectiveVectProj k)) (variablesEdge R))
  (i : ∀ j, R j ⟶ T) (c : ∀ j, variablesModule (R j) ⟶ variablesModule T)
  (hc : IsColimit (Cofan.mk (variablesModule T) c))
  (hic : ∀ j, c j ≫ variablesMap T =
    variablesMap (R j) ≫ (algebraToModule k).map ((polynomialToCommAlg k).map (i j)))

include hfree hc hic

omit [CharZero k] [Quasicategory (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1})]
  [Quasicategory (InfinityCat.underlying (connectiveVectProj k) : SSet.{u + 1})] hfree hc hic in
/-- A family of edges to a vertex is a homotopy of diagrams on its index set. -/
theorem exists_homotopy_of_edges {B : SSet.{u + 1}} {I : Type (u + 1)} {b : I → B _⦋0⦌}
    {t : B _⦋0⦌} (e : ∀ s, SSet.Edge (b s) t) :
    ∃ h : sset I ⊗ Δ[1] ⟶ B, ι₁ ≫ h = SSet.const t ∧
      (∀ s : (sset I) _⦋0⦌, (ι₀ ≫ h).app (op ⦋0⦌) s = b s) ∧
      ∀ s : (sset I) _⦋0⦌, (MapEdge.component h rfl rfl s).edge = (e s).edge := by
  obtain ⟨h, h₀, h₁, hh⟩ := DiscreteDiagram.exists_homotopy
    (p := (DiscreteDiagram.hom b : sset I ⟶ B)) (q := (SSet.const t : sset I ⟶ B))
    fun s => (e s).ofEq (DiscreteDiagram.hom_app_zero b s).symm (SSet.const_app_vertex _ _).symm
  exact ⟨h, h₁, fun s => (congrArg (fun φ : sset I ⟶ B => φ.app _ s) h₀).trans
    (DiscreteDiagram.hom_app_zero _ s), fun s => (congrArg SSet.Edge.edge (hh s) :)⟩

/-- Free algebra objects take coproducts of variables to coproducts. -/
theorem exists_isColimitCocone_polynomialObject :
    ∃ h : sset (ULift.{u + 1} J) ⊗ Δ[1] ⟶
        (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1}),
      IsColimitCocone h (polynomialObject T) ∧
        (∀ s : (sset (ULift.{u + 1} J)) _⦋0⦌,
          (ι₀ ≫ h).app (op ⦋0⦌) s = polynomialObject (R (s : ULift.{u + 1} J).down)) ∧
        ∀ s : (sset (ULift.{u + 1} J)) _⦋0⦌, (MapEdge.component h rfl rfl s).edge =
          (polynomialEdge (i (s : ULift.{u + 1} J).down)).edge := by
  obtain ⟨h, h₁, hp, he⟩ := exists_homotopy_of_edges fun s : ULift.{u + 1} J =>
    polynomialEdge (i s.down)
  exact ⟨h, DiscreteDiagram.isColimitCocone_of_existsUnique_family h₁
    (fun s : ULift.{u + 1} J => polynomialEdge (i s.down)) hp he fun M z v =>
      (hfree T).exists_unique_family_of_coproduct (fun s : ULift.{u + 1} J => hfree (R s.down))
        (fun s : ULift.{u + 1} J => polynomialEdge (i s.down))
        (fun s : ULift.{u + 1} J => (nerve.edgeMk (c s.down)).map (moduleComplexes k))
        (fun s => homotopyHom_comp_variablesEdge (i s.down) (c s.down) (hic s.down)) M
        (existsUnique_constCls_moduleComplexes c hc M) v, hp, he⟩

omit [CharZero k] [Quasicategory (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1})]
  [Quasicategory (InfinityCat.underlying (connectiveVectProj k) : SSet.{u + 1})] hfree hc hic in
/-- Represented presheaves take coproducts to products. -/
theorem isHomotopyProduct_map_homOfVertex {B : SSet.{u + 1}} [Quasicategory B]
    {Y : B ⟶ SSet.presheaves.{u} B} (hY : InfinityFoundations.IsYonedaEmbedding Y)
    {I : Type (u + 1)} {b : I → B _⦋0⦌} {t : B _⦋0⦌} (e : ∀ s, SSet.Edge (b s) t)
    {h : sset I ⊗ Δ[1] ⟶ B} (hcol : IsColimitCocone h t)
    (hp : ∀ s : (sset I) _⦋0⦌, (ι₀ ≫ h).app (op ⦋0⦌) s = b s)
    (he : ∀ s : (sset I) _⦋0⦌, (MapEdge.component h rfl rfl s).edge = (e s).edge) (x : B _⦋0⦌) :
    IsHomotopyProduct fun s : I =>
      (oppositeEdge (e s)).map (SSet.homOfVertex (Y.app (op ⦋0⦌) x)) := by
  have : Quasicategory SSet.kanComplexNerve.{u} := SSet.quasicategory_kanComplexNerve
  have : Quasicategory B.op := JoyalHorn.quasicategory_op
  have : Quasicategory B.op.op := JoyalHorn.quasicategory_op
  let φ := (opFunctorCompOpFunctorIso.{u + 1}.app B).symm
  have hk : IsColimitCocone (h ≫ φ.hom) (φ.hom.app _ t) := hcol.comp_iso φ
  obtain ⟨el, -, hel⟩ := hY.exists_elements
  obtain ⟨-, θ, -, hθ⟩ := hel (SSet.opObjEquiv.symm x)
  obtain ⟨hlim⟩ := hθ.nonempty_isLimit_fan_map exists_isColimitCocone_const_point
    (fun s => oppositeEdge (e s)) (exists_unique_family_of_op (fun s => oppositeEdge (e s)) hk
      (fun s => congrArg (fun t : B _⦋0⦌ => φ.hom.app (op ⦋0⦌) t) (hp s))
      (fun s => congrArg (fun t : B _⦋1⦌ => φ.hom.app (op ⦋1⦌) t) (he s)))
  exact fun w => ⟨fun v v' hv => Fan.IsLimit.hom_ext hlim _ _ (congrFun hv),
    fun m => ⟨Fan.IsLimit.lift hlim m, funext fun s => Fan.IsLimit.fac hlim m s⟩⟩

/-- So the maps out of them take coproducts of variables to products. -/
theorem isHomotopyProduct_polynomialMaps (hY : InfinityFoundations.IsYonedaEmbedding Y)
    (x : (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1}) _⦋0⦌) :
    IsHomotopyProduct fun s : ULift.{u + 1} J =>
      (opEdgeAt (i s.down)).map (SSet.homOfVertex ((polynomialMaps Y).app (op ⦋0⦌) x)) := by
  obtain ⟨h, hcol, hp, he⟩ := exists_isColimitCocone_polynomialObject hfree i c hc hic
  have hobj : ∀ S : PolynomialAlgebraCat k,
      (polynomialSources k).app (op ⦋0⦌) (opVertex S) =
        SSet.opObjEquiv.symm (polynomialObject S) := fun S =>
    (SSet.opObjEquiv.symm_apply_apply _).symm.trans
      (congrArg SSet.opObjEquiv.symm (polynomialSources_opVertex S))
  have hprod := isHomotopyProduct_map_homOfVertex hY (fun s : ULift.{u + 1} J =>
    polynomialEdge (i s.down)) hcol hp he x
  rw [homOfVertex_polynomialMaps]
  exact isHomotopyProduct_map_comp (φ := polynomialSources k)
    (F := SSet.homOfVertex (Y.app (op ⦋0⦌) x))
    (e' := fun s : ULift.{u + 1} J => oppositeEdge (polynomialEdge (i s.down))) hprod
    (hobj T) (fun s => hobj _) fun s => polynomialSources_opEdge (i s.down)

omit hfree hc hic

/-- The inclusion of unit vectors along a map of index sets. -/
def variablesInclusion {R T : PolynomialAlgebraCat k} (f : Fin R.arity → Fin T.arity) :
    variablesModule R ⟶ variablesModule T :=
  ModuleCat.ofHom (X := Fin R.arity → k) (Y := Fin T.arity → k)
    ((Pi.basisFun k (Fin R.arity)).constr k fun i => Pi.basisFun k (Fin T.arity) (f i))

omit [CharZero k]
  [Quasicategory (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1})]
  [Quasicategory (InfinityCat.underlying (connectiveVectProj k) : SSet.{u + 1})] in
/-- The inclusion takes a unit vector to the unit vector at its image. -/
theorem variablesInclusion_basisFun {R T : PolynomialAlgebraCat k}
    (f : Fin R.arity → Fin T.arity) (i : Fin R.arity) :
    (variablesInclusion f).hom (Pi.basisFun k (Fin R.arity) i) =
      Pi.basisFun k (Fin T.arity) (f i) :=
  ((Pi.basisFun k (Fin R.arity)).constr_basis k (fun i => Pi.basisFun k (Fin T.arity) (f i)) i :)

omit [Quasicategory (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1})]
  [Quasicategory (InfinityCat.underlying (connectiveVectProj k) : SSet.{u + 1})] in
/-- Renaming variables is compatible with their inclusion. -/
theorem variablesInclusion_comp_variablesMap {R T : PolynomialAlgebraCat k}
    (f : Fin R.arity → Fin T.arity) :
    variablesInclusion f ≫ variablesMap T = variablesMap R ≫ (algebraToModule k).map
      ((polynomialToCommAlg k).map (MvPolynomial.rename f : R ⟶ T)) := by
  refine ModuleCat.hom_ext ((Pi.basisFun k (Fin R.arity)).ext fun i => ?_)
  change (variablesMap T).hom ((variablesInclusion f).hom _) =
    MvPolynomial.rename f ((variablesMap R).hom _)
  exact ((congrArg (variablesMap T).hom (variablesInclusion_basisFun f i)).trans
    (variablesMap_basisFun T _)).trans ((MvPolynomial.rename_X f i).symm.trans
      (congrArg (MvPolynomial.rename f) (variablesMap_basisFun R i).symm))

/-- **The maps out of polynomial algebra objects preserve finite products.** -/
theorem isProductPreservingAlgebra_polynomialMaps (hY : InfinityFoundations.IsYonedaEmbedding Y)
    (hfree : ∀ R : PolynomialAlgebraCat k,
      IsUniversalArrow (commutativeAlgebraForget (connectiveVectProj k)) (variablesEdge R))
    (x : (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1}) _⦋0⦌) :
    IsProductPreservingAlgebra k (SSet.homOfVertex ((polynomialMaps Y).app (op ⦋0⦌) x)) := by
  refine ⟨?_, fun R S => ?_⟩
  · let T : PolynomialAlgebraCat k := ⟨0⟩
    have hb : ∀ {P : ModuleCat.{u} k} (f g : variablesModule T ⟶ P), f = g := fun f g =>
      ModuleCat.hom_ext ((Pi.basisFun k (Fin T.arity)).ext fun i => i.elim0)
    have h := isHomotopyProduct_polynomialMaps (J := Empty) (T := T) (R := fun j => j.elim)
      hfree (fun j => j.elim) (fun j => j.elim)
      (Cofan.IsColimit.mk _ (fun _ => 0) (fun _ j => j.elim) fun _ _ _ => hb _ _)
      (fun j => j.elim) hY x
    refine (takesToPoint_iff_isHomotopyProduct _ _).2 fun w =>
      ⟨fun v v' _ => (h w).1 (funext fun s => s.down.elim), fun m => ?_⟩
    obtain ⟨v, -⟩ := (h w).2 fun s => s.down.elim
    exact ⟨v, funext fun s => s.elim⟩
  · let T := R.sum S
    let P : Bool → PolynomialAlgebraCat k := fun b => bif b then S else R
    let f : ∀ b, Fin (P b).arity → Fin T.arity :=
      Bool.rec (Fin.castAdd S.arity) (Fin.natAdd R.arity)
    have hd : ∀ (t : Cofan fun b => variablesModule (P b)), ∃ d : variablesModule T ⟶ t.pt,
        ∀ b, variablesInclusion (f b) ≫ d = t.inj b := fun t => by
      refine ⟨ModuleCat.ofHom ((Pi.basisFun k (Fin T.arity)).constr k (Fin.append
        (fun i => (t.inj false).hom (Pi.basisFun k (Fin R.arity) i))
        fun i => (t.inj true).hom (Pi.basisFun k (Fin S.arity) i))), fun b => ?_⟩
      refine ModuleCat.hom_ext ((Pi.basisFun k (Fin (P b).arity)).ext fun i => ?_)
      refine (congrArg _ (variablesInclusion_basisFun (f b) i)).trans
        (((Pi.basisFun k (Fin T.arity)).constr_basis k _ _).trans ?_)
      cases b
      · exact Fin.append_left _ _ i
      · exact Fin.append_right _ _ i
    choose d hd using hd
    have hc : IsColimit (Cofan.mk (variablesModule T) fun b => variablesInclusion (f b)) :=
      Cofan.IsColimit.mk _ d hd fun t m hm => by
        refine ModuleCat.hom_ext ((Pi.basisFun k (Fin T.arity)).ext fun l => ?_)
        have key : ∀ (b : Bool) i, m.hom (Pi.basisFun k (Fin T.arity) (f b i)) =
            (d t).hom (Pi.basisFun k (Fin T.arity) (f b i)) := fun b i => by
          rw [← variablesInclusion_basisFun (f b) i]
          exact congrArg (fun φ : variablesModule (P b) ⟶ t.pt => φ.hom _)
            ((hm b).trans (hd t b).symm)
        exact l.addCases (fun i => key false i) fun i => key true i
    have h := isHomotopyProduct_polynomialMaps (R := P) (T := T) hfree
      (fun b => MvPolynomial.rename (f b)) _ hc
      (fun b => variablesInclusion_comp_variablesMap (f b)) hY x
    refine (takesToProduct_iff_isHomotopyProduct _ _ _).2 (h.congr rfl ?_ ?_)
    · rintro ⟨_ | _⟩ <;> rfl
    · rintro ⟨_ | _⟩ <;> rfl

end DerivedGeometry

end
