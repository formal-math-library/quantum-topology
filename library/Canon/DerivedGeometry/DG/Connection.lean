import Canon.DerivedGeometry.DG.SemifreeOperators

/-!
# Semifree dg modules with a connection along a derivation

A derivation `δ` of degree zero of a commutative dg algebra `R` plays the part of a vector field:
a connection along it on an `R`-module is an operator obeying the Leibniz rule over `δ`.  Tuples
of semifree modules with connections form an operator category, a multilinear map being a map
that commutes with the connections by the Leibniz rule.  For `R = k[x]` and `δ = d/dx` these are
the left modules over the Weyl algebra, with the tensor product over `k[x]`.

## Main definitions

* `DerivedGeometry.DGDerivation R`: derivations of degree zero;
* `DerivedGeometry.ConnectionModule δ`: semifree modules with a connection along `δ`;
* `DerivedGeometry.ConnectionTuples δ`: the operator category, with its functor `forget` to the
  operator category of semifree modules.
-/

universe u

open CategoryTheory Simplicial InfinityCat DerivedGeometry.Koszul

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A derivation of degree zero of a commutative dg algebra `R` over `k`: a `k`-linear map that
preserves degrees, satisfies the Leibniz rule and commutes with the differential.

See more: standard textbooks -/
structure DGDerivation (R : CommDGAlgCat.{u} k) where
  /-- The linear map. -/
  toLinearMap : R.obj.carrier →ₗ[k] R.obj.carrier
  /-- It preserves degrees. -/
  map_mem : ∀ {n : ℤ} {a : R.obj.carrier}, a ∈ R.obj.deg n → toLinearMap a ∈ R.obj.deg n
  /-- The Leibniz rule. -/
  map_mul : ∀ a b, toLinearMap (a * b) = toLinearMap a * b + a * toLinearMap b
  /-- It commutes with the differential. -/
  map_d : ∀ a, toLinearMap (R.obj.d a) = R.obj.d (toLinearMap a)

namespace DGDerivation

variable {R : CommDGAlgCat.{u} k} (δ : DGDerivation R)

@[simp] lemma map_one : δ.toLinearMap 1 = 0 := by
  have h := δ.map_mul 1 1
  rw [one_mul, one_mul, mul_one] at h
  exact left_eq_add.1 h

lemma map_twist (a : R.obj.carrier) :
    δ.toLinearMap (Twist.twist R.obj a) = Twist.twist R.obj (δ.toLinearMap a) := by
  induction a using DirectSum.Decomposition.inductionOn R.obj.deg with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | @homogeneous m a =>
    rw [Twist.twist_apply a.2, Twist.twist_apply (δ.map_mem a.2), map_zsmul]

end DGDerivation

variable {R : CommDGAlgCat.{u} k}

/-- A semifree dg module with a *connection* along a derivation `δ`: an additive operator `∇` of
degree zero that commutes with the differential and satisfies `∇ (r u) = δ r u + r ∇ u`.

See more: standard textbooks
Convention: one derivation gives one operator, so there is no curvature; the underlying module is semifree, as a model of an arbitrary one. -/
structure ConnectionModule (δ : DGDerivation R) where
  /-- The underlying semifree module. -/
  toSemifree : SemifreeModule R.obj
  /-- The operator. -/
  del : toSemifree.toDGModule.carrier →+ toSemifree.toDGModule.carrier
  /-- It has degree zero. -/
  del_mem : ∀ {n : ℤ} {u : toSemifree.toDGModule.carrier},
    u ∈ toSemifree.toDGModule.deg n → del u ∈ toSemifree.toDGModule.deg n
  /-- The Leibniz rule. -/
  del_smul : ∀ (r : R.obj.carrier) (u : toSemifree.toDGModule.carrier),
    del (r • u) = δ.toLinearMap r • u + r • del u
  /-- It commutes with the differential. -/
  del_d : ∀ u, del (toSemifree.toDGModule.d u) = toSemifree.toDGModule.d (del u)

namespace ConnectionModule

variable {δ : DGDerivation R}

/-- The connection applied to a homogeneous element. -/
noncomputable def derive (M : ConnectionModule δ) (x : M.toSemifree.toDGModule.Homog) :
    M.toSemifree.toDGModule.Homog :=
  ⟨x.degree, M.del x.val, M.del_mem x.mem⟩

/-- A semifree module whose differential has coefficients killed by `δ`, with the connection that
is `δ` on the coefficients and kills the generators. -/
noncomputable def ofConstant (δ : DGDerivation R) (M : SemifreeModule R.obj)
    (h : ∀ i j, δ.toLinearMap (M.differential i j) = 0) : ConnectionModule δ where
  toSemifree := M
  del := Finsupp.mapRange.addMonoidHom δ.toLinearMap.toAddMonoidHom
  del_mem hu i := δ.map_mem (hu i)
  del_smul r u := Finsupp.ext fun i => δ.map_mul r _
  del_d u := by
    change Finsupp.mapRange.addMonoidHom δ.toLinearMap.toAddMonoidHom
        (SemifreeModule.extendD R.obj M.differential u) =
      SemifreeModule.extendD R.obj M.differential
        (Finsupp.mapRange.addMonoidHom δ.toLinearMap.toAddMonoidHom u)
    induction (show M.basis →₀ R.obj.carrier from u) using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single i c =>
      rw [SemifreeModule.extendD_single, Finsupp.mapRange.addMonoidHom_apply,
        Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single,
        SemifreeModule.extendD_single, Finsupp.mapRange_add (map_add _)]
      congr 1
      · rw [Finsupp.mapRange_single]
        exact congrArg _ (δ.map_d c)
      · ext j
        change δ.toLinearMap (Twist.twist R.obj c * M.differential i j) =
          Twist.twist R.obj (δ.toLinearMap c) * M.differential i j
        rw [δ.map_mul, h, mul_zero, add_zero, δ.map_twist]

/-- The algebra as a module over itself, with the connection `δ`.

See more: standard textbooks -/
noncomputable abbrev unit (δ : DGDerivation R) : ConnectionModule δ :=
  ofConstant δ (SemifreeModule.unit R.obj) fun _ _ => map_zero _

end ConnectionModule

/-- The operator category of semifree modules with connections along `δ`: finite tuples of them,
a map being a map of the underlying tuples of semifree modules whose multilinear maps carry the
connection to the sum over the inputs of the connection applied to one of them.

See more: standard textbooks
Convention: a map out of a tuple represents a horizontal map out of the tensor product over the algebra, with the connection extended by the Leibniz rule. -/
structure ConnectionTuples (δ : DGDerivation R) where
  /-- The positions. -/
  index : FinPtd.{u}
  /-- The modules with their connections. -/
  obj : Fin index.card → ConnectionModule δ

namespace ConnectionTuples

variable {δ : DGDerivation R}

/-- The underlying tuple of semifree modules. -/
abbrev toSemifree (X : ConnectionTuples δ) : SemifreeOperators R :=
  ⟨X.index, fun a => (X.obj a).toSemifree⟩

/-- A map of the underlying tuples is *horizontal* if it commutes with the connections by the
Leibniz rule. -/
def IsHorizontal {X Y : ConnectionTuples δ} (F : X.toSemifree ⟶ Y.toSemifree) : Prop :=
  ∀ (j : Fin Y.index.card) (x : ∀ a, ((X.obj a).toSemifree.toDGModule).Homog),
    (Y.obj j).del ((F.1.maps j).toFun x) =
      ∑ a ∈ fibre F.1.indexHom j,
        (F.1.maps j).toFun (DGModule.slot x a ((X.obj a).derive (x a)))

lemma isHorizontal_id (X : ConnectionTuples δ) : IsHorizontal (𝟙 X.toSemifree) := by
  intro j x
  change (X.obj j).del (x j).val = ∑ a ∈ fibre (𝟙 X.index : X.index ⟶ X.index) j,
    (DGModule.slot x a ((X.obj a).derive (x a)) j).val
  rw [ModuleTuple.fibre_id, Finset.sum_singleton]
  simp [ConnectionModule.derive]

lemma isHorizontal_comp {X Y Z : ConnectionTuples δ} {F : X.toSemifree ⟶ Y.toSemifree}
    {G : Y.toSemifree ⟶ Z.toSemifree} (hF : IsHorizontal F) (hG : IsHorizontal G) :
    IsHorizontal (F ≫ G) := by
  intro l x
  have hS := isPreimage_fibre F.1.indexHom G.1.indexHom l
  set T := fibre G.1.indexHom l
  let y := MultilinearMap.values F.1.maps x
  let c : ℤ := (crossing F.1.indexHom
    (fibre (F.1.indexHom ≫ G.1.indexHom : X.index ⟶ Z.index) l) fun a => (x a).degree).negOnePow
  have deg : ∀ (a : Fin X.index.card) (b : Fin X.index.card),
      (DGModule.slot x a ((X.obj a).derive (x a)) b).degree = (x b).degree := fun a b => by
    rcases eq_or_ne b a with rfl | h
    · simp [ConnectionModule.derive]
    · simp [h]
  have inner : ∀ j ∈ T, (G.1.maps l).toFun (DGModule.slot y j ((Y.obj j).derive (y j))) =
      ∑ a ∈ fibre F.1.indexHom j, (G.1.maps l).toFun
        (MultilinearMap.values F.1.maps (DGModule.slot x a ((X.obj a).derive (x a)))) := by
    intro j hj
    classical
    let w : Fin X.index.card → ((Y.obj j).toSemifree.toDGModule).carrier := fun a =>
      (F.1.maps j).toFun (DGModule.slot x a ((X.obj a).derive (x a)))
    have hsum : ∀ a, ∑ b ∈ fibre F.1.indexHom j,
        (DGModule.slot x a ((X.obj a).derive (x a)) b).degree =
          ∑ b ∈ fibre F.1.indexHom j, (x b).degree := fun a =>
      Finset.sum_congr rfl fun b _ => deg a b
    have hw : ∀ a, w a ∈ ((Y.obj j).toSemifree.toDGModule).deg (y j).degree := fun a => by
      have h := (F.1.maps j).mem' (DGModule.slot x a ((X.obj a).derive (x a)))
      exact (congrArg (fun n => w a ∈ ((Y.obj j).toSemifree.toDGModule).deg n) (hsum a)).mp h
    have hd : (Y.obj j).derive (y j) =
        ⟨(y j).degree, ∑ a ∈ fibre F.1.indexHom j, w a, sum_mem fun a _ => hw a⟩ :=
      DGModule.Homog.ext rfl (hF j x)
    rw [hd]
    refine ((G.1.maps l).map_sum hj y _ w hw).trans (Finset.sum_congr rfl fun a ha => ?_)
    refine congrArg (G.1.maps l).toFun
      (Eq.trans ?_ (MultilinearMap.values_slot F.1.maps (mem_fibre.1 ha) x _).symm)
    exact congrArg (DGModule.slot y j)
      (DGModule.Homog.ext (hsum a).symm rfl)
  refine (map_zsmul (Z.obj l).del c _).trans
    ((congrArg (c • ·) ((hG l y).trans (Finset.sum_congr rfl inner))).trans ?_)
  let term : Fin X.index.card → ((Z.obj l).toSemifree.toDGModule).carrier := fun a =>
    (G.1.maps l).toFun (MultilinearMap.values F.1.maps (DGModule.slot x a ((X.obj a).derive (x a))))
  have regroup : c • ∑ j ∈ T, ∑ a ∈ fibre F.1.indexHom j, term a =
      ∑ a ∈ fibre (F.1.indexHom ≫ G.1.indexHom : X.index ⟶ Z.index) l, c • term a := by
    exact Finset.smul_sum.trans ((Finset.sum_congr rfl fun j _ => Finset.smul_sum).trans
      (hS.sum fun a => c • term a))
  refine regroup.trans (Finset.sum_congr rfl fun a _ => congrArg (fun z : ℤ => z • term a) ?_)
  exact congrArg (fun d => ((crossing F.1.indexHom _ d).negOnePow : ℤ)) (funext (deg a)).symm

/-- The category structure: the horizontal maps. -/
noncomputable instance category : Category.{u} (ConnectionTuples δ) where
  Hom X Y := {F : X.toSemifree ⟶ Y.toSemifree // IsHorizontal F}
  id X := ⟨𝟙 X.toSemifree, isHorizontal_id X⟩
  comp F G := ⟨F.1 ≫ G.1, isHorizontal_comp F.2 G.2⟩
  id_comp F := Subtype.ext (Category.id_comp F.1)
  comp_id F := Subtype.ext (Category.comp_id F.1)
  assoc F G H := Subtype.ext (Category.assoc F.1 G.1 H.1)

/-- The functor forgetting the connections.

See more: standard textbooks -/
noncomputable def forget (δ : DGDerivation R) : ConnectionTuples δ ⥤ SemifreeOperators R where
  obj X := X.toSemifree
  map F := F.1

/-- The map from the nerve to the nerve of pointed finite sets.

See more: standard textbooks -/
noncomputable def toNFin (δ : DGDerivation R) : nerve (ConnectionTuples δ) ⟶ NFin.{u + 1} :=
  nerveMap (forget δ) ≫ SemifreeOperators.toNFin R

/-- The quasi-isomorphisms of the underlying tuples, as edges of the nerve.

See more: standard textbooks -/
def quasiIsos (δ : DGDerivation R) : Set ((nerve (ConnectionTuples δ)) _⦋1⦌) :=
  (nerveMap (forget δ)).app _ ⁻¹' SemifreeOperators.quasiIsos R

end ConnectionTuples

end DerivedGeometry
