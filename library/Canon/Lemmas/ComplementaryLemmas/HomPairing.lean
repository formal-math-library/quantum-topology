import Canon.CategoryTheory.Linear.TwoVectorSpace.KapranovVoevodsky
import Canon.Lemmas.TwoVectorSpace.Classification
import Canon.Lemmas.TwoVectorSpace.MatrixCalculus

/-!
# The pairing of a 2-vector space by its spaces of maps

For a Kapranov–Voevodsky 2-vector space the pairing `⟨V, W⟩ = Hom(V, W)` is an equivalence from the
conjugate to the dual.  In every such pairing the simple objects are dual to one another, and the
pairing `Hom` is the only one, up to isomorphism, in which no simple object is orthogonal to itself.
On pairs of vector spaces the pairing `⟨(V, V'), (W, W')⟩ = Hom(V, W') ⊕ Hom(V', W)` is an
equivalence in which both simple objects are orthogonal to themselves.

* `ComplementaryLemmas.HomPairing.homPairing`, `ComplementaryLemmas.HomPairing.exists_perm_finrank`,
  `ComplementaryLemmas.HomPairing.nonempty_iso_homPairing`
* `ComplementaryLemmas.HomPairing.swapPairing`, `ComplementaryLemmas.HomPairing.isZero_swapPairing`
-/

universe u

open CategoryTheory Opposite

namespace ComplementaryLemmas.HomPairing

open KV2Vect

variable {k : Type u} [Field k] (X : KV2Vect k)

open ModuleCat in
/-- The morphisms between two objects of a 2-vector space form a finite-dimensional space. -/
instance finite_hom (V W : X.Carrier) : Module.Finite k (V ⟶ W) := by
  have := finite_carrier X V
  have := finite_carrier X W
  let φ : (V ⟶ W) →ₗ[k] (V →ₗ[k] W) :=
    { toFun := fun f => f.hom.hom.restrictScalars k
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine Module.Finite.of_injective φ fun f g h => ?_
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  exact LinearMap.congr_fun h v

/-- The functor `W ↦ Hom(V, W)`. -/
def homFunctor (V : X.Carrier) : X.Carrier ⥤ FGModuleCat.{u} k where
  obj W := FGModuleCat.of k (V ⟶ W)
  map f := FGModuleCat.ofHom (Linear.rightComp k V f)
  map_id W := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    exact Category.comp_id
  map_comp f g := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    exact fun h => (Category.assoc h f g).symm

instance additive_homFunctor (V : X.Carrier) : (homFunctor X V).Additive :=
  ⟨fun {W W' f g} => by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro h
    exact Preadditive.comp_add V W W' h f g⟩

instance linear_homFunctor (V : X.Carrier) : (homFunctor X V).Linear k :=
  ⟨fun {W W'} f r => by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro h
    exact Linear.comp_smul V W W' h r f⟩

variable (k) in
/-- Vector spaces as modules over the ring of functions on one point. -/
def point : FGModuleCat.{u} k ⥤ (⟨1⟩ : KV2Vect k).Carrier := inclusion ⟨1⟩ (0 : Fin 1)

instance additive_point : (point k).Additive := inclusion_additive ⟨1⟩ (0 : Fin 1)

instance linear_point : (point k).Linear k := inclusion_linear ⟨1⟩ (0 : Fin 1)

/-- The functor `W ↦ Hom(V, W)` as an object of the dual. -/
def homDual (V : X.Carrier) : X.Dual := ⟨homFunctor X V ⋙ point k⟩

/-- A morphism `V ⟶ V'` gives a transformation `Hom(V', -) ⟶ Hom(V, -)`. -/
def homDualMap {V V' : X.Carrier} (f : V ⟶ V') : homDual X V' ⟶ homDual X V :=
  show (homDual X V').functor ⟶ (homDual X V).functor from
    { app := fun W => (point k).map
        (X := (homFunctor X V').obj W) (Y := (homFunctor X V).obj W)
        (FGModuleCat.ofHom (Linear.leftComp k W f))
      naturality := fun W W' g => by
        apply FGModuleCat.hom_ext
        apply LinearMap.ext
        intro h
        exact (Category.assoc f h g).symm }

/-- The pairing `⟨V, W⟩ = Hom(V, W)` of a 2-vector space. -/
def homPairing : X.Conjugate ⥤ X.Dual where
  obj V := homDual X V.unop
  map f := homDualMap X f.unop
  map_id V := by
    refine NatTrans.ext (funext fun W => ?_)
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    exact Category.id_comp
  map_comp f g := by
    refine NatTrans.ext (funext fun W => ?_)
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    exact Category.assoc g.unop f.unop

instance additive_homPairing : (homPairing X).Additive :=
  ⟨fun {V V' f g} => by
    refine NatTrans.ext (funext fun W => ?_)
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    exact fun h => Preadditive.add_comp V'.unop V.unop W f.unop g.unop h⟩

instance linear_homPairing : (homPairing X).Linear k :=
  ⟨fun {V V'} f r => by
    refine NatTrans.ext (funext fun W => ?_)
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    exact fun h => Linear.smul_comp V'.unop V.unop W r f.unop h⟩

instance faithful_homPairing : (homPairing X).Faithful :=
  ⟨fun {V V' f g} h => Quiver.Hom.unop_inj (by
    have h1 := congrArg (fun η : homDual X V.unop ⟶ homDual X V'.unop =>
      (NatTrans.app (F := (homDual X V.unop).functor) (G := (homDual X V'.unop).functor) η
        V.unop).hom.hom (𝟙 V.unop)) h
    exact ((Category.comp_id f.unop).symm.trans h1).trans (Category.comp_id g.unop))⟩

instance full_homPairing : (homPairing X).Full :=
  ⟨fun {V V'} η => by
    let η' : (homDual X V.unop).functor ⟶ (homDual X V'.unop).functor := η
    let f : V'.unop ⟶ V.unop := (η'.app V.unop).hom.hom (𝟙 V.unop)
    refine ⟨f.op, NatTrans.ext (funext fun W => ?_)⟩
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro (g : V.unop ⟶ W)
    have h := congrArg (fun φ => φ.hom.hom (𝟙 V.unop)) (η'.naturality g)
    refine Eq.trans ?_ (Eq.trans h.symm ?_)
    · rfl
    · exact congrArg (η'.app W).hom.hom (Category.id_comp g)⟩

/-- A matrix of isomorphisms gives an isomorphism of 1-morphisms. -/
noncomputable def ofMatrixCongr {X Y : KV2Vect k}
    {M N : Fin X.rank → Fin Y.rank → FGModuleCat.{u} k} (φ : ∀ i j, M i j ≅ N i j) :
    (ofMatrix M : X ⟶ Y) ≅ ofMatrix N where
  hom := ofMatrixMap fun i j => (φ i j).hom
  inv := ofMatrixMap fun i j => (φ i j).inv
  hom_inv_id := by
    refine NatTrans.ext (funext fun V => ?_)
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext j i
    refine (LinearMap.lTensor_comp_apply ((component X i).obj V) (φ i j).inv.hom.hom
      (φ i j).hom.hom.hom (x j i)).symm.trans ?_
    have h : (φ i j).inv.hom.hom ∘ₗ (φ i j).hom.hom.hom = LinearMap.id :=
      congrArg (fun f => f.hom.hom) (φ i j).hom_inv_id
    rw [h]
    exact LinearMap.lTensor_id_apply _ _ _
  inv_hom_id := by
    refine NatTrans.ext (funext fun V => ?_)
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext j i
    refine (LinearMap.lTensor_comp_apply ((component X i).obj V) (φ i j).hom.hom.hom
      (φ i j).inv.hom.hom (x j i)).symm.trans ?_
    have h : (φ i j).hom.hom.hom ∘ₗ (φ i j).inv.hom.hom = LinearMap.id :=
      congrArg (fun f => f.hom.hom) (φ i j).inv_hom_id
    rw [h]
    exact LinearMap.lTensor_id_apply _ _ _

/-- A 1-morphism of 2-vector spaces is determined by the dimensions in its matrix. -/
theorem nonempty_iso_of_finrank_matrix {X Y : KV2Vect k} (F G : X ⟶ Y)
    (h : ∀ i j, Module.finrank k (Hom.matrix F i j) = Module.finrank k (Hom.matrix G i j)) :
    Nonempty (F ≅ G) := by
  obtain ⟨e⟩ := nonempty_iso_ofMatrix F
  obtain ⟨e'⟩ := nonempty_iso_ofMatrix G
  exact ⟨e ≪≫ ofMatrixCongr (fun i j =>
    (LinearEquiv.ofFinrankEq _ _ (h i j)).toFGModuleCatIso) ≪≫ e'.symm⟩

open ModuleCat in
/-- The maps from a module to the `i`-th simple module are the linear forms on its `i`-th
component. -/
theorem finrank_hom_simple (V : X.Carrier) (i : Fin X.rank) :
    Module.finrank k (V ⟶ simple X i) = Module.finrank k ((component X i).obj V) := by
  have := finite_carrier X V
  let e : Module.Dual k (LinearMap.range (coordIdem X i V)) →ₗ[k] (V ⟶ simple X i) :=
    { toFun := toSimple V i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he : Function.Bijective e := by
    refine ⟨fun φ ψ h => ?_, fun f => ?_⟩
    · apply LinearMap.ext
      rintro ⟨_, w, rfl⟩
      exact congrArg (fun g => (show k from g.hom.hom w)) h
    · refine ⟨(f.hom.hom.restrictScalars k).comp (LinearMap.range (coordIdem X i V)).subtype, ?_⟩
      apply FGModuleCat.hom_ext
      apply LinearMap.ext
      intro w
      refine (map_smul f.hom.hom (Pi.single i (1 : k) : Fin X.rank → k) w).trans ?_
      change (Pi.single i (1 : k) : Fin X.rank → k) i * (show k from f.hom.hom w) = _
      rw [Pi.single_eq_same, one_mul]
  rw [← (LinearEquiv.ofBijective e he).finrank_eq]
  exact Subspace.dual_finrank_eq

open ModuleCat in
/-- A vector space over the point has one component, itself. -/
theorem finrank_component_point (V : FGModuleCat.{u} k) (j : Fin 1) :
    Module.finrank k ((component (⟨1⟩ : KV2Vect k) j).obj ((point k).obj V)) =
      Module.finrank k V := by
  have h : coordIdem (⟨1⟩ : KV2Vect k) j ((point k).obj V) = LinearMap.id := by
    apply LinearMap.ext
    intro v
    change (Pi.single j (1 : k) : Fin 1 → k) 0 • (show V from v) = (show V from v)
    rw [Subsingleton.elim j 0, Pi.single_eq_same, one_smul]
  change Module.finrank k (LinearMap.range (coordIdem (⟨1⟩ : KV2Vect k) j ((point k).obj V))) = _
  rw [h, LinearMap.range_id, finrank_top]
  rfl

theorem finrank_matrix_homDual (V : X.Carrier) (i : Fin X.rank) (j : Fin 1) :
    Module.finrank k (Hom.matrix (Y := ⟨1⟩) (homDual X V) i j) =
      Module.finrank k ((component X i).obj V) :=
  (finrank_component_point (FGModuleCat.of k (V ⟶ simple X i)) j).trans (finrank_hom_simple X V i)

/-- Every functor to vector spaces is represented by an object. -/
instance essSurj_homPairing : (homPairing X).EssSurj :=
  ⟨fun F => by
    let m (i : Fin X.rank) : ℕ := Module.finrank k (Hom.matrix (Y := ⟨1⟩) F i (0 : Fin 1))
    let V : X.Carrier := (ofMatrix (X := ⟨1⟩) (Y := X) fun _ i =>
      FGModuleCat.of k (Fin (m i) → k)).functor.obj (simple ⟨1⟩ (0 : Fin 1))
    have hV (i : Fin X.rank) : Module.finrank k ((component X i).obj V) = m i := by
      refine (finrank_component_ofMatrix _ _ i).trans ((Fin.sum_univ_one _).trans ?_)
      rw [finrank_component_simple, if_pos rfl, one_mul]
      exact Module.finrank_fin_fun k
    refine ⟨.op V, nonempty_iso_of_finrank_matrix (Y := ⟨1⟩) _ F fun i j => ?_⟩
    rw [Subsingleton.elim j 0]
    exact (finrank_matrix_homDual X V i _).trans (hV i)⟩

instance isEquivalence_homPairing : (homPairing X).IsEquivalence where

open ModuleCat in
/-- A module with a nonzero `i`-th component and with no endomorphisms but the scalars is isomorphic
to the `i`-th simple module. -/
theorem nonempty_iso_simple {V : X.Carrier} {i : Fin X.rank}
    (h : Module.finrank k ((component X i).obj V) ≠ 0)
    (hV : ∀ f : V ⟶ V, ∃ c : k, f = c • 𝟙 V) : Nonempty (V ≅ simple X i) := by
  obtain ⟨v, hv⟩ : ∃ v : LinearMap.range (coordIdem X i V), v ≠ 0 := by
    by_contra! h'
    have : Subsingleton (LinearMap.range (coordIdem X i V)) :=
      ⟨fun x y => (h' x).trans (h' y).symm⟩
    exact h (Module.finrank_zero_of_subsingleton (M := LinearMap.range (coordIdem X i V)))
  obtain ⟨φ, hφ⟩ : ∃ φ : LinearMap.range (coordIdem X i V) →ₗ[k] k, φ v = 1 := by
    by_contra! h'
    refine hv ((Module.forall_dual_apply_eq_zero_iff k v).1 fun φ => ?_)
    by_contra hφ
    exact h' ((φ v)⁻¹ • φ) (inv_mul_cancel₀ hφ)
  have h1 : ofSimple V i v ≫ toSimple V i φ = 𝟙 _ := by
    rw [ofSimple_comp_toSimple, hφ, one_smul]
  obtain ⟨c, hc⟩ := hV (toSimple V i φ ≫ ofSimple V i v)
  refine ⟨⟨toSimple V i φ, ofSimple V i v, ?_, h1⟩⟩
  have h2 : 𝟙 (simple X i) = c • 𝟙 (simple X i) := by
    calc 𝟙 (simple X i)
        = ofSimple V i v ≫ (toSimple V i φ ≫ ofSimple V i v) ≫ toSimple V i φ := by
          rw [Category.assoc, h1, Category.comp_id, h1]
      _ = c • 𝟙 (simple X i) := by
          rw [hc, Linear.smul_comp, Category.id_comp, Linear.comp_smul, h1]
  have h3 : (1 : k) = c := by
    have := congrArg (fun f =>
      (show k from f.hom.hom (show CoordModule X.rank i k from (1 : k)))) h2
    exact this.trans (mul_one c)
  rw [hc, ← h3, one_smul]

/-- The endomorphisms of a simple module are the scalars. -/
theorem exists_eq_smul_id_simple (i : Fin X.rank) (f : simple X i ⟶ simple X i) :
    ∃ c : k, f = c • 𝟙 (simple X i) := by
  refine ⟨f.hom.hom (1 : k), ?_⟩
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro (x : k)
  have h := map_smul f.hom.hom (Pi.single i x : Fin X.rank → k)
    (show CoordModule X.rank i k from (1 : k))
  have h1 : (Pi.single i x : Fin X.rank → k) • (show CoordModule X.rank i k from (1 : k)) =
      (show CoordModule X.rank i k from x) := by
    change (Pi.single i x : Fin X.rank → k) i * (1 : k) = x
    rw [Pi.single_eq_same, mul_one]
  rw [h1] at h
  refine h.trans ?_
  change (Pi.single i x : Fin X.rank → k) i * (show k from f.hom.hom (1 : k)) =
    (show k from f.hom.hom (1 : k)) * x
  rw [Pi.single_eq_same, mul_comm]

theorem not_isZero_simple (i : Fin X.rank) : ¬ Limits.IsZero (simple X i) := fun h =>
  one_ne_zero (α := k) (congrArg (fun f => (show k from f.hom.hom (show CoordModule _ i k from
    (1 : k)))) ((Limits.IsZero.iff_id_eq_zero (simple X i)).1 h))

/-- A linear equivalence permutes the simple objects. -/
theorem exists_perm_iso_simple (T : X.Carrier ⥤ X.Carrier) [T.Additive] [T.Linear k]
    [T.IsEquivalence] :
    ∃ σ : Equiv.Perm (Fin X.rank), ∀ i, Nonempty (T.obj (simple X i) ≅ simple X (σ i)) := by
  have hT (i : Fin X.rank) : ∃ j, Nonempty (T.obj (simple X i) ≅ simple X j) := by
    obtain ⟨j, hj⟩ : ∃ j, Module.finrank k ((component X j).obj (T.obj (simple X i))) ≠ 0 := by
      by_contra! h
      refine not_isZero_simple X i ((Limits.IsZero.iff_id_eq_zero _).2 (T.map_injective ?_))
      rw [T.map_id, T.map_zero]
      exact (Limits.IsZero.iff_id_eq_zero _).1 (isZero_of_finrank_component_eq_zero X _ h)
    refine ⟨j, nonempty_iso_simple X hj fun f => ?_⟩
    obtain ⟨g, rfl⟩ := T.map_surjective f
    obtain ⟨c, rfl⟩ := exists_eq_smul_id_simple X i g
    exact ⟨c, by rw [T.map_smul, T.map_id]⟩
  choose σ hσ using hT
  refine ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.1 fun i j h => ?_), hσ⟩
  obtain ⟨a⟩ := hσ i
  obtain ⟨b⟩ := hσ j
  have e := (FGModuleCat.isoToLinearEquiv ((component X i).mapIso
    (T.preimageIso (a ≪≫ eqToIso (by rw [h]) ≪≫ b.symm)))).finrank_eq
  rw [finrank_component_simple, finrank_component_simple, if_pos rfl] at e
  by_contra hij
  rw [if_neg fun h => hij h.symm] at e
  exact one_ne_zero e

/-- Every pairing that is an equivalence comes from the pairing `Hom` by a linear equivalence in the
first argument. -/
theorem exists_iso_op_comp_homPairing (E : X.Conjugate ⥤ X.Dual) [E.Additive] [E.Linear k]
    [E.IsEquivalence] : ∃ (T : X.Carrier ⥤ X.Carrier) (_ : T.Additive) (_ : T.Linear k),
      T.IsEquivalence ∧ Nonempty (T.op ⋙ homPairing X ≅ E) := by
  let G : X.Conjugate ⥤ X.Conjugate := E ⋙ (homPairing X).inv
  have : (homPairing X).asEquivalence.functor.Additive := additive_homPairing X
  have : (homPairing X).asEquivalence.functor.Linear k := linear_homPairing X
  have : (homPairing X).inv.Additive := (homPairing X).asEquivalence.inverse_additive
  have : (homPairing X).inv.Linear k := (homPairing X).asEquivalence.inverseLinear k
  have : G.Additive := inferInstanceAs (E ⋙ (homPairing X).inv).Additive
  have : G.Linear k := inferInstanceAs ((E ⋙ (homPairing X).inv).Linear k)
  have : G.IsEquivalence := inferInstanceAs (E ⋙ (homPairing X).inv).IsEquivalence
  exact ⟨G.unop, ⟨fun {_ _ f g} => congrArg Quiver.Hom.unop (G.map_add (f := f.op) (g := g.op))⟩,
    ⟨fun f r => congrArg Quiver.Hom.unop (G.map_smul r f.op)⟩,
    G.asEquivalence.unop.isEquivalence_functor,
    ⟨Functor.isoWhiskerRight G.unopOpIso (homPairing X) ≪≫
      Functor.isoWhiskerLeft E (homPairing X).asEquivalence.counitIso ≪≫ E.rightUnitor⟩⟩

/-- The values on simple objects of a pairing that comes from the pairing `Hom` by `T`. -/
theorem finrank_of_iso {T : X.Carrier ⥤ X.Carrier} {E : X.Conjugate ⥤ X.Dual}
    (e : T.op ⋙ homPairing X ≅ E) (i j : Fin X.rank) :
    Module.finrank k ((component ⟨1⟩ (0 : Fin 1)).obj
      ((E.obj (op (simple X i))).functor.obj (simple X j))) =
        Module.finrank k ((component X j).obj (T.obj (simple X i))) := by
  let a : homDual X (T.obj (simple X i)) ≅ E.obj (op (simple X i)) := e.app _
  let b : (homDual X (T.obj (simple X i))).functor.obj (simple X j) ≅
      (E.obj (op (simple X i))).functor.obj (simple X j) :=
    ⟨a.hom.app _, a.inv.app _, NatTrans.congr_app a.hom_inv_id _, NatTrans.congr_app a.inv_hom_id _⟩
  exact (FGModuleCat.isoToLinearEquiv ((component ⟨1⟩ (0 : Fin 1)).mapIso b)).finrank_eq.symm.trans
    (finrank_matrix_homDual X _ j 0)

/-- **In a pairing that is an equivalence the simple objects are dual to one another**: there is a
permutation `σ` such that the value on the `i`-th and the `j`-th simple object is a line if
`j = σ i`, and zero if not. -/
theorem exists_perm_finrank (E : X.Conjugate ⥤ X.Dual) [E.Additive] [E.Linear k]
    [E.IsEquivalence] : ∃ σ : Equiv.Perm (Fin X.rank), ∀ i j,
      Module.finrank k ((component ⟨1⟩ (0 : Fin 1)).obj
        ((E.obj (op (simple X i))).functor.obj (simple X j))) = if σ i = j then 1 else 0 := by
  obtain ⟨T, _, _, _, ⟨e⟩⟩ := exists_iso_op_comp_homPairing X E
  obtain ⟨σ, hσ⟩ := exists_perm_iso_simple X T
  refine ⟨σ, fun i j => ?_⟩
  obtain ⟨a⟩ := hσ i
  rw [finrank_of_iso X e, (FGModuleCat.isoToLinearEquiv ((component X j).mapIso a)).finrank_eq,
    finrank_component_simple]

/-- A pairing that is an equivalence and in which no simple object is orthogonal to itself is
isomorphic to the pairing `Hom`. -/
theorem nonempty_iso_homPairing (E : X.Conjugate ⥤ X.Dual) [E.Additive] [E.Linear k]
    [E.IsEquivalence]
    (h : ∀ i, ¬ Limits.IsZero ((E.obj (op (simple X i))).functor.obj (simple X i))) :
    Nonempty (E ≅ homPairing X) := by
  obtain ⟨T, _, _, _, ⟨e⟩⟩ := exists_iso_op_comp_homPairing X E
  obtain ⟨σ, hσ⟩ := exists_perm_finrank X E
  have hi (i : Fin X.rank) : σ i = i := by
    by_contra hi
    exact h i (isZero_of_finrank_component_eq_zero ⟨1⟩ _ fun j => by
      rw [Subsingleton.elim j 0, hσ, if_neg hi])
  obtain ⟨t⟩ := nonempty_iso_of_finrank_matrix (⟨T⟩ : X ⟶ X) (𝟙 X) fun i j =>
    (finrank_of_iso X e i j).symm.trans ((hσ i j).trans (by rw [hi, finrank_matrix_id]))
  let t' : T ≅ 𝟭 X.Carrier := ⟨t.hom, t.inv, t.hom_inv_id, t.inv_hom_id⟩
  exact ⟨e.symm ≪≫ Functor.isoWhiskerRight (NatIso.op t'.symm ≪≫ Functor.opId _) (homPairing X) ≪≫
    (homPairing X).leftUnitor⟩

/-- The dimension of the space of maps, in terms of the dimensions of the components. -/
theorem finrank_hom (V W : X.Carrier) : Module.finrank k (V ⟶ W) =
    ∑ i, Module.finrank k ((component X i).obj W) * Module.finrank k ((component X i).obj V) := by
  obtain ⟨e⟩ := nonempty_iso_ofMatrix (Y := ⟨1⟩) (homDual X V)
  let e' : (homDual X V).functor.obj W ≅
      (ofMatrixFunctor (Hom.matrix (Y := ⟨1⟩) (homDual X V))).obj W :=
    ⟨e.hom.app W, e.inv.app W, NatTrans.congr_app e.hom_inv_id W, NatTrans.congr_app e.inv_hom_id W⟩
  refine (finrank_component_point (FGModuleCat.of k (V ⟶ W)) 0).symm.trans
    ((FGModuleCat.isoToLinearEquiv ((component ⟨1⟩ (0 : Fin 1)).mapIso e')).finrank_eq.trans
      ((finrank_component_ofMatrix _ W _).trans (Finset.sum_congr rfl fun i _ => ?_)))
  exact congrArg _ (finrank_matrix_homDual X V i 0)

/-- Objects that are orthogonal in the pairing `Hom` have only the zero map between them. -/
theorem eq_zero_of_isZero {V W : X.Carrier}
    (h : Limits.IsZero (((homPairing X).obj (op V)).functor.obj W)) (f : V ⟶ W) : f = 0 :=
  congrArg (fun g => g.hom.hom f) ((Limits.IsZero.iff_id_eq_zero _).1 h)

/-- In the pairing `Hom` only a zero object is orthogonal to itself. -/
theorem isZero_of_isZero_homPairing {V : X.Carrier}
    (h : Limits.IsZero (((homPairing X).obj (op V)).functor.obj V)) : Limits.IsZero V :=
  (Limits.IsZero.iff_id_eq_zero V).2 (eq_zero_of_isZero X h (𝟙 V))

/-- An additive functor applied to the first argument keeps the pairing additive. -/
theorem additive_op_comp_homPairing (T : X.Carrier ⥤ X.Carrier) [T.Additive] :
    (T.op ⋙ homPairing X).Additive := inferInstance

/-- A linear functor applied to the first argument keeps the pairing linear. -/
theorem linear_op_comp_homPairing (T : X.Carrier ⥤ X.Carrier) [T.Linear k] :
    (T.op ⋙ homPairing X).Linear k :=
  have : T.op.Linear k := ⟨fun f r => congrArg Quiver.Hom.op (T.map_smul r f.unop)⟩
  inferInstance

variable (k) in
/-- The exchange of the two coordinates. -/
noncomputable def swap : (⟨2⟩ : KV2Vect k).Carrier ⥤ (⟨2⟩ : KV2Vect k).Carrier :=
  ofMatrixFunctor fun i j => FGModuleCat.of k (Fin (if i = j then 0 else 1) → k)

instance : (swap k).Additive := ofMatrixFunctor_additive _

instance : (swap k).Linear k := ofMatrixFunctor_linear _

theorem nonempty_swap_comp_swap : Nonempty (swap k ⋙ swap k ≅ 𝟭 _) := by
  have h (n : ℕ) : Module.finrank k (FGModuleCat.of k (Fin n → k)) = n := Module.finrank_fin_fun k
  obtain ⟨e⟩ := nonempty_iso_of_finrank_matrix (X := ⟨2⟩) (Y := ⟨2⟩) (⟨swap k ⋙ swap k⟩ : Hom _ _)
    (𝟙 (⟨2⟩ : KV2Vect k)) fun i j => by
      refine (finrank_matrix_comp_ofMatrix (X := ⟨2⟩) (Y := ⟨2⟩) (Z := ⟨2⟩) _ _ i j).trans
        (Eq.trans ?_ (finrank_matrix_id _ i j).symm)
      refine (Fin.sum_univ_two _).trans ((congrArg₂ (· + ·) (congrArg₂ (· * ·) (h _) (h _))
        (congrArg₂ (· * ·) (h _) (h _))).trans ?_)
      change Fin 2 at i j
      fin_cases i <;> fin_cases j <;> rfl
  exact ⟨⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩⟩

instance isEquivalence_swap : (swap k).IsEquivalence := by
  obtain ⟨e⟩ := nonempty_swap_comp_swap (k := k)
  exact (CategoryTheory.Equivalence.mk _ _ e.symm e).isEquivalence_functor

variable (k) in
/-- The pairing `⟨(V, V'), (W, W')⟩ = Hom(V, W') ⊕ Hom(V', W)` of pairs of vector spaces. -/
noncomputable def swapPairing : (⟨2⟩ : KV2Vect k).Conjugate ⥤ (⟨2⟩ : KV2Vect k).Dual :=
  (swap k).op ⋙ homPairing ⟨2⟩

instance isEquivalence_swapPairing : (swapPairing k).IsEquivalence :=
  have := isEquivalence_homPairing (⟨2⟩ : KV2Vect k)
  Functor.isEquivalence_trans (swap k).op (homPairing ⟨2⟩)

instance additive_swapPairing : (swapPairing k).Additive := additive_op_comp_homPairing ⟨2⟩ (swap k)

instance linear_swapPairing : (swapPairing k).Linear k := linear_op_comp_homPairing ⟨2⟩ (swap k)

/-- In it a simple object is orthogonal to itself. -/
theorem isZero_swapPairing (i : Fin 2) : Limits.IsZero
    (((swapPairing k).obj (op (simple ⟨2⟩ i))).functor.obj (simple ⟨2⟩ i)) :=
  isZero_of_finrank_component_eq_zero ⟨1⟩ _ fun j => by
    refine (finrank_matrix_homDual ⟨2⟩ ((swap k).obj (simple ⟨2⟩ i)) i j).trans ?_
    refine (finrank_matrix_ofMatrix (X := ⟨2⟩) (Y := ⟨2⟩) _ i i).trans ?_
    exact (Module.finrank_fin_fun k).trans (if_pos rfl)

variable (k) in
/-- The functor that doubles a vector space. -/
noncomputable def double : (⟨1⟩ : KV2Vect k).Carrier ⥤ (⟨1⟩ : KV2Vect k).Carrier :=
  ofMatrixFunctor fun _ _ => FGModuleCat.of k (Fin 2 → k)

instance : (double k).Additive := ofMatrixFunctor_additive _

instance : (double k).Linear k := ofMatrixFunctor_linear _

/-- The components of a zero object are zero. -/
theorem finrank_component_eq_zero {V : X.Carrier} (h : Limits.IsZero V) (i : Fin X.rank) :
    Module.finrank k ((component X i).obj V) = 0 := by
  have : Subsingleton ((component X i).obj V) := ModuleCat.isZero_iff_subsingleton.1
    ((forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).map_isZero ((component X i).map_isZero h))
  exact Module.finrank_zero_of_subsingleton

/-- Twice a vector space is zero only if the space is. -/
theorem isZero_of_isZero_double {V : (⟨1⟩ : KV2Vect k).Carrier}
    (h : Limits.IsZero ((double k).obj V)) : Limits.IsZero V :=
  isZero_of_finrank_component_eq_zero ⟨1⟩ V fun (i : Fin 1) => by
    have h0 := (Fin.sum_univ_one _).symm.trans ((finrank_component_ofMatrix (X := ⟨1⟩) (Y := ⟨1⟩)
      (fun _ _ => FGModuleCat.of k (Fin 2 → k)) V i).symm.trans (finrank_component_eq_zero ⟨1⟩ h i))
    rw [Subsingleton.elim i 0]
    exact (mul_eq_zero.1 h0).resolve_right
      fun h => two_ne_zero ((Module.finrank_fin_fun k).symm.trans h)

variable (k) in
/-- The pairing `⟨V, W⟩ = Hom(V, W) ⊕ Hom(V, W)` of vector spaces. -/
noncomputable def doublePairing : (⟨1⟩ : KV2Vect k).Conjugate ⥤ (⟨1⟩ : KV2Vect k).Dual :=
  (double k).op ⋙ homPairing ⟨1⟩

instance additive_doublePairing : (doublePairing k).Additive :=
  additive_op_comp_homPairing ⟨1⟩ (double k)

instance linear_doublePairing : (doublePairing k).Linear k :=
  linear_op_comp_homPairing ⟨1⟩ (double k)

/-- In it the value on the field and itself is a plane. -/
theorem finrank_doublePairing : Module.finrank k ((component ⟨1⟩ (0 : Fin 1)).obj
    (((doublePairing k).obj (op (simple ⟨1⟩ (0 : Fin 1)))).functor.obj (simple ⟨1⟩ (0 : Fin 1)))) =
      2 := by
  refine (finrank_of_iso ⟨1⟩ (Iso.refl (doublePairing k)) (0 : Fin 1) (0 : Fin 1)).trans ?_
  exact (finrank_matrix_ofMatrix (X := ⟨1⟩) (Y := ⟨1⟩) _ (0 : Fin 1) (0 : Fin 1)).trans
    (Module.finrank_fin_fun k)

end ComplementaryLemmas.HomPairing
