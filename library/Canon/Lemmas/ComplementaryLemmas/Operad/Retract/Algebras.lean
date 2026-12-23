import Canon.AlgebraicTopology.Quasicategory.Operad.QuasiUnital
import Canon.AlgebraicTopology.Spectrum.RingSpectrum.Ek
import Canon.Lemmas.ComplementaryLemmas.Operad.Retract.CommaInitial
import Canon.Lemmas.ComplementaryLemmas.Operad.Retract.InertFunctors
import Canon.Lemmas.ComplementaryLemmas.Operad.Retract.Label
import Canon.Lemmas.ComplementaryLemmas.Operad.Retract.UnderZero

/-!
# Algebras in the product of the associative operad with an object with a retract

The algebras in the product of the associative operad with the nerve of `0` and `X` are the objects,
and so are the objects under `0`.

## Main definitions and results

* `ComplementaryLemmas.Retract.toPointed`: the functor from algebras to objects under `0`.
* `ComplementaryLemmas.Retract.algebraOf`: the algebra of an object.
* `ComplementaryLemmas.Retract.exists_free`: the free algebra on `X` is `X`.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite SSet Published3

noncomputable section

namespace ComplementaryLemmas.Retract

/-- The product of the associative operad with the nerve. -/
abbrev assFst : assNerve.{0} ⊗ nerve Obj ⟶ assNerve.{0} := fst _ _

/-- The category underlying the product is the nerve. -/
def under : underlyingCategory (assFst ≫ assProj) ⟶ nerve Obj := underlyingι _ ≫ snd _ _

instance : IsIso under := isIso_underlying

/-- The zero object. -/
def zero : (underlyingCategory (assFst ≫ assProj)) _⦋0⦌ :=
  (inv under).app _ (vertex false)

/-- The object of the zero object. -/
theorem under_zero : under.app _ zero = vertex false :=
  congrArg (fun φ => φ.app (op ⦋0⦌) (vertex false)) (IsIso.inv_hom_id under)

instance : IsIso (underSlice.proj zero) := isIso_underSlice_proj under _ under_zero

/-- The objects under the zero object. -/
def pointed : underSlice zero ⟶ nerve Obj := underSlice.proj zero ≫ under

instance : IsIso pointed := by unfold pointed; infer_instance

/-- The inert functors from the associative operad to the product. -/
def eval : (assocAlgebras assFst : SSet.{0}) ⟶ nerve Obj :=
  (assocAlgebras assFst).ι ≫ pullback.fst _ _ ≫ evalAt _ (assVertex 1) ≫ snd _ _

instance : IsIso eval := isIso_eval _ rfl

/-- The objects of the underlying category lie over the place of the operad. -/
theorem comp_fst_eq_const {T : SSet.{0}} (t : T ⟶ underlyingCategory (assFst ≫ assProj)) :
    (t ≫ underlyingι _) ≫ assFst = const (assVertex 1) :=
  eq_const_of_comp_assProj _ (by
    rw [Category.assoc, Category.assoc, pullback.condition, comp_const, comp_const])

/-- Two maps to the product agree when their parts in the nerve agree and they lie over the place of
the operad. -/
theorem hom_ext_over {T : SSet.{0}} {f g : T ⟶ assNerve.{0} ⊗ nerve Obj}
    (hf : f ≫ assFst = const (assVertex 1)) (hg : g ≫ assFst = const (assVertex 1))
    (h : f ≫ snd _ _ = g ≫ snd _ _) : f = g :=
  CartesianMonoidalCategory.hom_ext _ _ (hf.trans hg.symm) h

/-- The functor from algebras to objects under the zero object. -/
def toPointed : (assocAlgebras assFst : SSet.{0}) ⟶ underSlice zero := eval ≫ inv pointed

instance : IsIso toPointed := by unfold toPointed; infer_instance

/-- The functor keeps the objects of the algebras. -/
theorem toPointed_comp : toPointed ≫ underSlice.proj zero ≫ underlyingι (assFst ≫ assProj) =
    assocAlgebraForget assFst ≫ monoidalι assFst := by
  refine hom_ext_over ?_ ?_ ?_
  · rw [← Category.assoc toPointed]
    exact comp_fst_eq_const _
  · rw [Category.assoc, pullback.condition, comp_const, comp_const]
  · have h : (toPointed ≫ underSlice.proj zero ≫ underlyingι (assFst ≫ assProj)) ≫ snd _ _ =
        eval := by
      rw [Category.assoc, Category.assoc]
      change (eval ≫ inv pointed) ≫ pointed = eval
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    refine h.trans ?_
    have h' : relativeFunctorSpace.eval (𝟙 _) assFst (assVertex 1) ≫ monoidalι assFst =
        pullback.fst _ _ ≫ evalAt _ (assVertex 1) := pullback.lift_fst _ _ _
    exact congrArg (fun f => (assocAlgebras assFst).ι ≫ f ≫ snd _ _) h'.symm

/-- The functor of algebras with a constant part in the nerve. -/
def constantFunctor (x : (nerve Obj) _⦋0⦌) : (relativeFunctorSpace (𝟙 assNerve.{0}) assFst) _⦋0⦌ :=
  (OverMaps.equiv (𝟙 assNerve.{0}) assFst ⦋0⦌).symm
    ⟨lift (fst _ _) (const x), by rw [lift_fst, Category.comp_id]⟩

/-- The family of maps of the functor with a constant part. -/
theorem toMap_constantFunctor (x : (nerve Obj) _⦋0⦌) :
    OverMaps.toMap (constantFunctor x) = lift (fst _ _) (const x) :=
  congrArg Subtype.val (Equiv.apply_symm_apply (OverMaps.equiv (𝟙 assNerve.{0}) assFst ⦋0⦌) _)

/-- The map of the functor with a constant part. -/
theorem toHom_constantFunctor (x : (nerve Obj) _⦋0⦌) :
    relativeFunctorSpace.toHom (constantFunctor x) = lift (𝟙 _) (const x) := by
  rw [OverMaps.toHom_eq, toMap_constantFunctor, comp_lift, lift_fst, comp_const]

/-- A constant map sends edges to degenerate edges. -/
theorem const_app_edge {T : SSet.{0}} (x : (nerve Obj) _⦋0⦌) (e : T _⦋1⦌) :
    (const x : T ⟶ nerve Obj).app _ e = (nerve Obj).σ 0 x :=
  congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ => (nerve Obj).map f.op x)
    (SimplexCategory.isTerminalZero.hom_ext _ _)

/-- The algebra of an object. -/
def algebraOf (x : (nerve Obj) _⦋0⦌) : (assocAlgebras assFst : SSet.{0}) _⦋0⦌ :=
  ⟨constantFunctor x, (OverMaps.mem_edgePreservingFunctors_iff _).2 fun v e he => by
    rw [toMap_constantFunctor]
    exact (congrArg (fun z => IsInertOver (assFst ≫ assProj) ((e, z) :
      (assNerve.{0} ⊗ nerve Obj : SSet.{0}) _⦋1⦌))
        (const_app_edge x ((Δ[0] : SSet.{0}).map (SimplexCategory.σ 0).op v))).mpr
        (isInertOver_degenerate he x)⟩

/-- The object of the algebra of an object. -/
theorem eval_algebraOf (x : (nerve Obj) _⦋0⦌) : eval.app _ (algebraOf x) = x := by
  refine (eval_app (constantFunctor x)).trans ?_
  rw [toMap_constantFunctor, lift_snd, comp_const, SSet.yonedaEquiv_const]

/-- A simplex is determined by its value under an isomorphism. -/
theorem app_ext {S T : SSet.{0}} (g : S ⟶ T) [IsIso g] {n : SimplexCategoryᵒᵖ} {x y : S.obj n}
    (h : g.app _ x = g.app _ y) : x = y := by
  have key (z : S.obj n) : (inv g).app _ (g.app _ z) = z :=
    congrArg (fun φ => φ.app n z) (IsIso.hom_inv_id g)
  rw [← key x, h, key]

/-- The zero object under itself. -/
theorem pointed_const :
    pointed.app _ (⟨const zero, comp_const _ _⟩ : (underSlice zero) _⦋0⦌) = vertex false := by
  refine (congrArg (under.app _) ?_).trans under_zero
  change SSet.yonedaEquiv (_ ≫ const zero) = zero
  exact (congrArg SSet.yonedaEquiv (comp_const _ _)).trans (SSet.yonedaEquiv_const _)

/-- The functor to the objects under the zero object keeps the object. -/
theorem toPointed_pointed : toPointed ≫ pointed = eval := by
  rw [toPointed, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- The algebra of the zero object goes to the zero object under itself. -/
theorem toPointed_algebraOf : toPointed.app _ (algebraOf (vertex false)) =
    (⟨const zero, comp_const _ _⟩ : (underSlice zero) _⦋0⦌) :=
  app_ext pointed ((congrArg (fun φ => φ.app (op ⦋0⦌) (algebraOf (vertex false)))
    toPointed_pointed).trans ((eval_algebraOf _).trans pointed_const.symm))

/-- The algebra of an object is trivial. -/
theorem isTrivialAlgebra_algebraOf (x : (nerve Obj) _⦋0⦌) : IsTrivialAlgebra assFst assProj
    (relativeFunctorSpace.toHom ((assocAlgebras assFst).ι.app _ (algebraOf x))) := fun e _ => by
  have h := isCocartesianEdge_degenerate (𝟙 assNerve.{0}) (e := e)
    (fun _ _ τ _ sq => ⟨⟨τ, by rw [← sq.w, Category.comp_id], Category.comp_id _⟩⟩) x
  rw [Category.comp_id, ← const_app_edge x e] at h
  exact (congrArg (fun φ => IsCocartesianEdge assFst (φ.app (op ⦋1⦌) e))
    (toHom_constantFunctor x)).mpr h

/-- The value of an inverse. -/
theorem inv_app {S T : SSet.{0}} (g : S ⟶ T) [IsIso g] {n : SimplexCategoryᵒᵖ} (x : T.obj n) :
    g.app _ ((inv g).app _ x) = x :=
  congrArg (fun φ => φ.app n x) (IsIso.inv_hom_id g)

/-- The object `X` under the zero object. -/
def object : (underSlice zero) _⦋0⦌ := (inv pointed).app _ (vertex true)

/-- The object of `X` under the zero object. -/
theorem pointed_object : pointed.app _ object = vertex true := inv_app pointed _

/-- The algebra of `X` goes to `X` under the zero object. -/
theorem toPointed_object : toPointed.app _ (algebraOf (vertex true)) = object :=
  app_ext pointed ((congrArg (fun φ => φ.app (op ⦋0⦌) (algebraOf (vertex true)))
    toPointed_pointed).trans ((eval_algebraOf _).trans pointed_object.symm))

instance : Quasicategory (underSlice zero) := InfinityCat.quasicategory_of_iso (asIso pointed).symm

instance : Quasicategory (assocAlgebras assFst : SSet.{0}) :=
  InfinityCat.quasicategory_of_iso (asIso eval).symm

instance : Quasicategory (underlyingCategory (assFst ≫ assProj)) :=
  InfinityCat.quasicategory_of_iso (asIso under).symm

/-- The free algebra on `X` is `X`. -/
theorem exists_free : ∃ v : (comma (const (X := Δ[0]) object) toPointed) _⦋0⦌, IsHomInitial _ v ∧
    (comma.toProd _ _ ≫ snd _ _).app _ v = algebraOf (vertex true) ∧
      arrowEdge ((comma.toArrow _ _).app _ v) = (underSlice zero).σ 0 object :=
  exists_isHomInitial_comma toPointed (Edge.mk ((underSlice zero).σ 0 object)
    (δ_comp_σ_succ_apply 0 _) ((δ_comp_σ_self_apply (0 : Fin 1) _).trans toPointed_object.symm))
    (isUniversalArrow_of_isIso _ _ rfl)

/-- The edge of `X ⟶ 0` in a copy of the nerve. -/
def edgeIn {S : SSet.{0}} (g : S ⟶ nerve Obj) [IsIso g] {x y : S _⦋0⦌}
    (hx : g.app _ x = vertex true) (hy : g.app _ y = vertex false) : Edge x y :=
  Edge.mk ((inv g).app _ zeroEdge)
    (app_ext g (by rw [δ_naturality_apply, inv_app, δ_one_zeroEdge, hx]))
    (app_ext g (by rw [δ_naturality_apply, inv_app, δ_zero_zeroEdge, hy]))

/-- The map of the edge of `X ⟶ 0` in a copy of the nerve. -/
theorem edgeIn_comp {S : SSet.{0}} (g : S ⟶ nerve Obj) [IsIso g] {x y : S _⦋0⦌}
    (hx : g.app _ x = vertex true) (hy : g.app _ y = vertex false) :
    SSet.yonedaEquiv.symm (edgeIn g hx hy).edge ≫ g = arrow := by
  rw [SSet.yonedaEquiv_symm_comp]
  exact (congrArg SSet.yonedaEquiv.symm (inv_app g zeroEdge)).trans
    (Equiv.symm_apply_apply _ arrow)

/-- Maps to a copy of the nerve. -/
theorem eq_inv_comp {S T : SSet.{0}} (g : S ⟶ nerve Obj) [IsIso g] {f : T ⟶ S} {k : T ⟶ nerve Obj}
    (h : f ≫ g = k) : k ≫ inv g = f := by
  rw [← h, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

/-- A constant map sends the edge of a simplex to a degenerate edge. -/
theorem yonedaEquiv_const_one {S : SSet.{0}} (x : S _⦋0⦌) :
    SSet.yonedaEquiv (const x : Δ[1] ⟶ S) = S.σ 0 x :=
  congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ => S.map f.op x) (SimplexCategory.isTerminalZero.hom_ext _ _)

/-- The object of an object under the zero object. -/
theorem inv_pointed_proj : inv pointed ≫ underSlice.proj zero = inv under := by
  refine (IsIso.inv_comp_eq pointed).2 (eq_inv_comp under ?_).symm
  rfl

/-- A constant map has one value. -/
theorem const_app_zero {S T : SSet.{0}} (x : S _⦋0⦌) (t : T _⦋0⦌) :
    (const x : T ⟶ S).app _ t = x :=
  (congrArg (fun f : ⦋0⦌ ⟶ ⦋0⦌ => S.map f.op x)
    (SimplexCategory.isTerminalZero.hom_ext _ (𝟙 _))).trans (by rw [op_id, S.map_id]; rfl)

/-- No colours. -/
abbrev noColours : SSet.{0} := ((⊥ : (Δ[0] : SSet.{0}).Subcomplex) : SSet.{0})

/-- The colours of no algebra. -/
abbrev noColour : noColours ⟶ assNerve.{0} := Subcomplex.isInitialBot.to _

/-- There is one family of objects without colours. -/
def isTerminalNoColours (B : SSet.{0}) : IsTerminal ((ihom noColours).obj B) :=
  IsTerminal.ofUniqueHom (fun Z => curry (fst noColours Z ≫ Subcomplex.isInitialBot.to B))
    fun _ _ => uncurry_injective (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x =>
      (show False from x.1.2).elim)

instance (y : ((ihom noColours).obj (assNerve.{0} ⊗ nerve Obj)) _⦋0⦌) :
    IsIso (const (X := Δ[0]) y) :=
  isIso_of_isTerminal stdSimplex.isTerminalObj₀ (isTerminalNoColours _) _

/-- The inert functors from the associative operad to the product, as modules over no algebra. -/
abbrev modules : (relativeFunctorSpace (𝟙 assNerve.{0}) assFst).Subcomplex :=
  edgePreservingFunctors _ _ (IsInertOver (𝟙 assNerve.{0} ≫ assProj))
    (IsInertOver (assFst ≫ assProj))

/-- The object of a module. -/
def moduleValue : (modules : SSet.{0}) ⟶ nerve Obj :=
  modules.ι ≫ pullback.fst _ _ ≫ evalAt _ (assVertex 1) ≫ snd _ _

instance isIso_moduleValue : IsIso moduleValue := isIso_eval _ (Category.id_comp _)

/-- An algebra as a module keeps its object. -/
theorem restrict_moduleValue (h : ∀ e, IsInertOver (𝟙 assNerve.{0} ≫ assProj) e →
    IsInertOver assProj ((𝟙 assNerve.{0} : assNerve.{0} ⟶ _).app _ e)) :
    edgePreservingFunctors.restrict assFst (𝟙 assNerve.{0}) (Category.comp_id _) h ≫ moduleValue =
      eval := by
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ pullback.fst _ _ ≫ evalAt _ (assVertex 1) ≫ snd _ _)
    (Subcomplex.lift_ι _ _)).trans ?_
  simp only [Category.assoc, pullback.lift_fst_assoc, MonoidalClosed.pre_id, NatTrans.id_app]
  rfl

/-- The algebra of an edge as a module. -/
theorem restrict_inv_eval (h : ∀ e, IsInertOver (𝟙 assNerve.{0} ≫ assProj) e →
    IsInertOver assProj ((𝟙 assNerve.{0} : assNerve.{0} ⟶ _).app _ e)) (e : (nerve Obj) _⦋1⦌) :
    (edgePreservingFunctors.restrict assFst (𝟙 assNerve.{0}) (Category.comp_id _) h).app _
      ((inv eval).app _ e) = (inv moduleValue).app _ e :=
  app_ext moduleValue ((congrArg (fun φ : (assocAlgebras assFst : SSet.{0}) ⟶ nerve Obj =>
    φ.app (op ⦋1⦌) ((inv eval).app _ e)) (restrict_moduleValue h)).trans
      ((inv_app eval e).trans (inv_app moduleValue e).symm))

/-- The modules lie over the place of the operad. -/
theorem moduleEval_comp : (modules.ι ≫ pullback.fst _ _ ≫ evalAt _ (assVertex 1)) ≫ assFst =
    const (assVertex 1) := by
  have h' : relativeFunctorSpace.eval (𝟙 _) assFst (assVertex 1) ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ evalAt _ (assVertex 1) := pullback.lift_fst _ _ _
  have h := congrArg (fun f => modules.ι ≫ f ≫ assFst) h'
  refine h.symm.trans ?_
  beta_reduce
  rw [Category.assoc, pullback.condition, comp_const, comp_const, comp_const]
  rfl

end ComplementaryLemmas.Retract
