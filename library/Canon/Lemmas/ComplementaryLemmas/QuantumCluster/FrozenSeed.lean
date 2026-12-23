/-
The cluster modular group of a seed with all vertices frozen.
-/
import Canon.Skein.Cluster.FockGoncharov.ModularGroup

/-!
# Seeds with all vertices frozen

A seed whose vertices are all frozen has no mutations, so its cluster modular group consists of the
permutations of the vertices that keep the multipliers and the form. For three vertices in cyclic
order, as for the coordinates on the sides of a single triangle, these are the three rotations.

* `ComplementaryLemmas.FrozenSeed.clusterModularGroupEquiv`: the cluster modular group of a seed with all
  vertices frozen is the group of its symmetries.
* `ComplementaryLemmas.FrozenSeed.card_clusterModularGroup_of_cyclic`: three vertices in cyclic order.
-/

open CategoryTheory ClusterEnsemble ClusterEnsemble.LatticeSeed

noncomputable section

namespace ComplementaryLemmas.FrozenSeed

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ]

/-- The permutations of the vertices of a seed that keep its frozen subset, its multipliers and its
form. -/
def symmetryGroup (s : LatticeSeed I Λ) : Subgroup (Equiv.Perm I) where
  carrier := {σ | (∀ a, σ a ∈ s.frozen ↔ a ∈ s.frozen) ∧ (∀ a, s.d (σ a) = s.d a) ∧
    ∀ a b, s.form (s.basis (σ a)) (s.basis (σ b)) = s.form (s.basis a) (s.basis b)}
  one_mem' := ⟨fun _ => Iff.rfl, fun _ => rfl, fun _ _ => rfl⟩
  mul_mem' := fun {σ τ} h h' => ⟨fun a => (h.1 (τ a)).trans (h'.1 a),
    fun a => (h.2.1 (τ a)).trans (h'.2.1 a), fun a b => (h.2.2 (τ a) (τ b)).trans (h'.2.2 a b)⟩
  inv_mem' := fun {σ} h => ⟨fun a => by simpa using (h.1 (σ⁻¹ a)).symm,
    fun a => by simpa using (h.2.1 (σ⁻¹ a)).symm,
    fun a b => by simpa using (h.2.2 (σ⁻¹ a) (σ⁻¹ b)).symm⟩

/-- Isomorphisms of seeds compose. -/
def isoTrans {s t u : LatticeSeed I Λ} (e : s.Iso t) (e' : t.Iso u) : s.Iso u where
  σ := e'.σ * e.σ
  frozen_iff a := (e'.frozen_iff (e.σ a)).trans (e.frozen_iff a)
  d_eq a := (e'.d_eq (e.σ a)).trans (e.d_eq a)
  form_eq a b := (e'.form_eq (e.σ a) (e.σ b)).trans (e.form_eq a b)

/-- Isomorphisms of seeds have inverses. -/
def isoSymm {s t : LatticeSeed I Λ} (e : s.Iso t) : t.Iso s where
  σ := e.σ⁻¹
  frozen_iff a := by simpa using (e.frozen_iff (e.σ⁻¹ a)).symm
  d_eq a := by simpa using (e.d_eq (e.σ⁻¹ a)).symm
  form_eq a b := by simpa using (e.form_eq (e.σ⁻¹ a) (e.σ⁻¹ b)).symm

open Classical in
/-- The permutation of the vertices under a step, on seeds whose vertices are all frozen. -/
def stepPerm (s t : LatticeSeed I Λ) : s.ClusterStep t → Equiv.Perm I
  | .mutate _ _ => 1
  | .iso e => if ∀ a, a ∈ s.frozen then e.σ else 1

/-- The permutation of the vertices as a map to a groupoid with one object. -/
def permPrefunctor : LatticeSeed I Λ ⥤q SingleObj (Equiv.Perm I) where
  obj _ := SingleObj.star _
  map e := stepPerm _ _ e

/-- The permutation of the vertices under a cluster transformation between seeds whose vertices are
all frozen. -/
def total {s t : LatticeSeed I Λ} (c : s.ClusterTransformation t) : Equiv.Perm I :=
  (Quiver.FreeGroupoid.lift permPrefunctor).map
    (composePath ((Quiver.FreeGroupoid.of _).mapPath c))

theorem total_nil {s : LatticeSeed I Λ} :
    total (Quiver.Path.nil : s.ClusterTransformation s) = 1 := by
  rw [total, Prefunctor.mapPath_nil, composePath_nil, CategoryTheory.Functor.map_id]
  rfl

theorem total_cons {s t u : LatticeSeed I Λ} (c : s.ClusterTransformation t)
    (e : t.ClusterStep u) : total (Quiver.Path.cons c e) = stepPerm t u e * total c := by
  rw [total, Prefunctor.mapPath_cons, composePath_cons, Functor.map_comp, SingleObj.comp_as_mul]
  have h := Prefunctor.congr_hom (Quiver.FreeGroupoid.lift_spec permPrefunctor) e
  rw [Quiver.homOfEq_rfl] at h
  rw [show (Quiver.FreeGroupoid.lift permPrefunctor).map ((Quiver.FreeGroupoid.of _).map e) =
    permPrefunctor.map e from h]
  rfl

omit [Fintype I] [DecidableEq I] in
/-- Relabellings of the coordinates of a homomorphism compose. -/
theorem comp_equiv {M M' M'' A : Type*} [AddCommGroup M] [AddCommGroup M'] [AddCommGroup M'']
    [AddCommGroup A] (b : Module.Basis I ℤ M) (b' : Module.Basis I ℤ M')
    (b'' : Module.Basis I ℤ M'') (x : M'' →+ A) (σ τ : Equiv.Perm I) :
    (x.comp (b'.equiv b'' τ).toLinearMap.toAddMonoidHom).comp
        (b.equiv b' σ).toLinearMap.toAddMonoidHom =
      x.comp (b.equiv b'' (σ.trans τ)).toLinearMap.toAddMonoidHom := by
  apply AddMonoidHom.toIntLinearMap_injective
  refine b.ext fun i => ?_
  simp only [AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.comp_apply,
    LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe, Module.Basis.equiv_apply,
    Equiv.trans_apply]

omit [Fintype I] [DecidableEq I] in
/-- The identity relabelling of the coordinates of a homomorphism. -/
theorem comp_equiv_one {M A : Type*} [AddCommGroup M] [AddCommGroup A] (b : Module.Basis I ℤ M)
    (x : M →+ A) : x.comp (b.equiv b (1 : Equiv.Perm I).symm).toLinearMap.toAddMonoidHom = x := by
  apply AddMonoidHom.toIntLinearMap_injective
  refine b.ext fun i => ?_
  simp only [AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.comp_apply,
    LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe, Module.Basis.equiv_apply]
  rfl

/-- On seeds with all vertices frozen a cluster transformation relabels the coordinates. -/
theorem toriMap_of_frozen {s t : LatticeSeed I Λ} (hs : ∀ a, a ∈ s.frozen)
    (c : s.ClusterTransformation t) : (∀ a, a ∈ t.frozen) ∧ ∀ (K : Type) [CommRing K],
      (∀ x, (c.toriMap K).1 x = some (x.comp
        (t.basis.equiv s.basis (total c).symm).toLinearMap.toAddMonoidHom)) ∧
      ∀ a, (c.toriMap K).2 a = some (a.comp
        (t.quasidualBasis.equiv s.quasidualBasis (total c).symm).toLinearMap.toAddMonoidHom) := by
  induction c with
  | nil =>
    refine ⟨hs, fun K _ => ⟨fun x => ?_, fun a => ?_⟩⟩
    · rw [total_nil, comp_equiv_one]
      rfl
    · rw [total_nil, comp_equiv_one]
      rfl
  | @cons t u c e ih =>
    cases e with
    | mutate k hk => exact absurd (ih.1 k) hk
    | iso e =>
      have h1 : (total (Quiver.Path.cons c (ClusterStep.iso e))).symm =
          e.σ.symm.trans (total c).symm := by
        rw [total_cons, stepPerm, if_pos ih.1]
        rfl
      refine ⟨fun a => ?_, fun K _ => ⟨fun x => ?_, fun a => ?_⟩⟩
      · have := (e.frozen_iff (e.σ.symm a)).2 (ih.1 _)
        rwa [Equiv.apply_symm_apply] at this
      · rw [h1, ← comp_equiv u.basis t.basis s.basis]
        simp only [ClusterTransformation.toriMap, (ih.2 K).1, Option.bind_some, ClusterStep.xMap]
      · rw [h1, ← comp_equiv u.quasidualBasis t.quasidualBasis s.quasidualBasis]
        simp only [ClusterTransformation.toriMap, (ih.2 K).2, Option.bind_some, ClusterStep.aMap]

/-- On seeds that are not all frozen the permutation is not recorded. -/
theorem total_of_not_frozen {s t : LatticeSeed I Λ} (hs : ¬ ∀ a, a ∈ s.frozen)
    (c : s.ClusterTransformation t) : (¬ ∀ a, a ∈ t.frozen) ∧ total c = 1 := by
  induction c with
  | nil => exact ⟨hs, total_nil⟩
  | @cons t u c e ih =>
    cases e with
    | mutate k hk => exact ⟨ih.1, by rw [total_cons, ih.2, stepPerm, one_mul]⟩
    | iso e =>
      refine ⟨fun h => ih.1 fun a => (e.frozen_iff a).1 (h _), ?_⟩
      rw [total_cons, ih.2, stepPerm, if_neg ih.1, one_mul]

/-- A loop of cluster transformations of a seed with all vertices frozen is trivial if and only if
it leaves all vertices in place. -/
theorem isTrivial_iff {s : LatticeSeed I Λ} (hs : ∀ a, a ∈ s.frozen)
    (c : s.ClusterTransformation s) : c.IsTrivial ↔ total c = 1 := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨i, hi⟩ : ∃ i, (total c).symm i ≠ i := by
      by_contra hcon
      push Not at hcon
      exact hne (Equiv.ext fun i => by
        rw [Equiv.Perm.one_apply, ← Equiv.eq_symm_apply, hcon])
    let x : Λ →+ Additive ℚˣ :=
      (s.basis.constr ℤ fun j => Additive.ofMul (if j = i then -1 else 1 : ℚˣ)).toAddMonoidHom
    have hx : ∀ j, x (s.basis j) = Additive.ofMul (if j = i then -1 else 1 : ℚˣ) := fun j => by
      simp only [x, LinearMap.toAddMonoidHom_coe, Module.Basis.constr_basis]
    have h1 := (h ℚ).1 x _ (((toriMap_of_frozen hs c).2 ℚ).1 x)
    have h2 := congrArg (fun y : Λ →+ Additive ℚˣ => y (s.basis i)) h1
    simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe,
      Module.Basis.equiv_apply, hx, if_neg hi, if_pos] at h2
    have h3 := congrArg (fun u : ℚˣ => (u : ℚ)) (Additive.ofMul.injective h2)
    norm_num at h3
  · intro h K _
    refine ⟨fun x y hy => ?_, fun a b hb => ?_⟩
    · rw [((toriMap_of_frozen hs c).2 K).1, h, comp_equiv_one] at hy
      exact (Option.some.inj hy).symm
    · rw [((toriMap_of_frozen hs c).2 K).2, h, comp_equiv_one] at hb
      exact (Option.some.inj hb).symm

/-- The permutation of the vertices on the cluster modular groupoid. -/
def permFunctor : ClusterModularGroupoid I Λ ⥤ SingleObj (Equiv.Perm I) :=
  CategoryTheory.Quotient.lift _ (Quiver.FreeGroupoid.lift permPrefunctor) (by
    rintro _ _ _ _ ⟨c, h⟩
    rw [CategoryTheory.Functor.map_id]
    rename_i s
    by_cases hs : ∀ a, a ∈ s.frozen
    · exact (isTrivial_iff hs c).1 h
    · exact (total_of_not_frozen hs c).2)

/-- A seed as an object of the cluster modular groupoid. -/
abbrev point (s : LatticeSeed I Λ) : ClusterModularGroupoid I Λ :=
  (CategoryTheory.Quotient.functor TrivialHomRel).obj ((Quiver.FreeGroupoid.of _).obj s)

/-- The class of a cluster transformation in the cluster modular groupoid. -/
def pathClass {s t : LatticeSeed I Λ} (c : s.ClusterTransformation t) :
    point s ⟶ point t :=
  (CategoryTheory.Quotient.functor TrivialHomRel).map
    (composePath ((Quiver.FreeGroupoid.of _).mapPath c))

/-- The class of an isomorphism of seeds. -/
def isoClass {s t : LatticeSeed I Λ} (e : s.Iso t) :
    point s ⟶ point t :=
  (CategoryTheory.Quotient.functor TrivialHomRel).map
    ((Quiver.FreeGroupoid.of _).map (ClusterStep.iso e : s.ClusterStep t))

/-- The class of a cluster transformation that ends with an isomorphism. -/
theorem pathClass_cons {s t u : LatticeSeed I Λ} (c : s.ClusterTransformation t) (e : t.Iso u) :
    pathClass (Quiver.Path.cons c (ClusterStep.iso e)) = pathClass c ≫ isoClass e := by
  rw [pathClass, Prefunctor.mapPath_cons, composePath_cons, CategoryTheory.Functor.map_comp]
  rfl

/-- The class of the empty cluster transformation. -/
theorem pathClass_nil {s : LatticeSeed I Λ} :
    pathClass (Quiver.Path.nil : s.ClusterTransformation s) = 𝟙 _ := by
  rw [pathClass, Prefunctor.mapPath_nil, composePath_nil, CategoryTheory.Functor.map_id]

/-- A loop of a seed with all vertices frozen that leaves them in place has trivial class. -/
theorem pathClass_eq_id {s : LatticeSeed I Λ} (hs : ∀ a, a ∈ s.frozen)
    (c : s.ClusterTransformation s) (h : total c = 1) : pathClass c = 𝟙 _ :=
  (CategoryTheory.Quotient.sound _ (TrivialHomRel.of c ((isTrivial_iff hs c).2 h))).trans
    (CategoryTheory.Functor.map_id _ _)

omit [DecidableEq I] in
/-- The frozen subset under an isomorphism of seeds. -/
theorem frozen_of_iso {s t : LatticeSeed I Λ} (hs : ∀ a, a ∈ s.frozen) (e : s.Iso t) (a : I) :
    a ∈ t.frozen := by
  have := (e.frozen_iff (e.σ.symm a)).2 (hs _)
  rwa [Equiv.apply_symm_apply] at this

/-- An automorphism of a seed with all vertices frozen that leaves them in place has trivial
class. -/
theorem isoClass_eq_id {s : LatticeSeed I Λ} (hs : ∀ a, a ∈ s.frozen) (e : s.Iso s)
    (h : e.σ = 1) : isoClass e = 𝟙 _ := by
  have h1 := pathClass_eq_id hs (Quiver.Path.cons Quiver.Path.nil (ClusterStep.iso e))
    (by rw [total_cons, total_nil, stepPerm, if_pos hs, h, one_mul])
  rwa [pathClass_cons, pathClass_nil, Category.id_comp] at h1

/-- The class of the inverse of an isomorphism of seeds with all vertices frozen. -/
theorem isoClass_symm {s t : LatticeSeed I Λ} (hs : ∀ a, a ∈ s.frozen) (e : s.Iso t) :
    isoClass e ≫ isoClass (isoSymm e) = 𝟙 _ := by
  have h1 := pathClass_eq_id hs (Quiver.Path.cons (Quiver.Path.cons Quiver.Path.nil
    (ClusterStep.iso e)) (ClusterStep.iso (isoSymm e)))
    (by rw [total_cons, total_cons, total_nil, stepPerm, if_pos (frozen_of_iso hs e), stepPerm,
          if_pos hs, mul_one]
        exact inv_mul_cancel e.σ)
  rwa [pathClass_cons, pathClass_cons, pathClass_nil, Category.id_comp] at h1

/-- The class of a composition of isomorphisms of seeds with all vertices frozen. -/
theorem isoClass_trans {s t u : LatticeSeed I Λ} (hs : ∀ a, a ∈ s.frozen) (e : s.Iso t)
    (e' : t.Iso u) : isoClass e ≫ isoClass e' = isoClass (isoTrans e e') := by
  have h1 := pathClass_eq_id hs (Quiver.Path.cons (Quiver.Path.cons (Quiver.Path.cons
    Quiver.Path.nil (ClusterStep.iso e)) (ClusterStep.iso e'))
      (ClusterStep.iso (isoSymm (isoTrans e e'))))
    (by rw [total_cons, total_cons, total_cons, total_nil, stepPerm,
          if_pos (frozen_of_iso hs (isoTrans e e')), stepPerm, if_pos (frozen_of_iso hs e),
          stepPerm, if_pos hs, mul_one]
        exact inv_mul_cancel (e'.σ * e.σ))
  rw [pathClass_cons, pathClass_cons, pathClass_cons, pathClass_nil, Category.id_comp] at h1
  rw [← cancel_mono (isoClass (isoSymm (isoTrans e e'))), h1, isoClass_symm hs]

/-- The formal inverse of an isomorphism of seeds with all vertices frozen is its inverse. -/
theorem isoClass_symm_eq {s t : LatticeSeed I Λ} (hs : ∀ a, a ∈ s.frozen) (e : s.Iso t) :
    isoClass (isoSymm e) = (CategoryTheory.Quotient.functor TrivialHomRel).map
      (Groupoid.inv ((Quiver.FreeGroupoid.of _).map (ClusterStep.iso e : s.ClusterStep t))) := by
  rw [← cancel_epi (isoClass e), isoClass_symm hs, isoClass, ← CategoryTheory.Functor.map_comp,
    Groupoid.comp_inv, CategoryTheory.Functor.map_id]

/-- On seeds with all vertices frozen every morphism of the cluster modular groupoid is the class of
an isomorphism of seeds. -/
theorem exists_isoClass_eq {s t : LatticeSeed I Λ} (hs : ∀ a, a ∈ s.frozen)
    (f : point s ⟶ point t) : ∃ e : s.Iso t, isoClass e = f := by
  obtain ⟨g, rfl⟩ := (CategoryTheory.Quotient.functor TrivialHomRel).map_surjective f
  obtain ⟨p, rfl⟩ := (CategoryTheory.Quotient.functor
    (@Quiver.FreeGroupoid.redStep (LatticeSeed I Λ) _)).map_surjective g
  induction p with
  | nil => exact ⟨⟨1, fun _ => Iff.rfl, fun _ => rfl, fun _ _ => rfl⟩, isoClass_eq_id hs _ rfl⟩
  | @cons t u p q ih =>
    obtain ⟨e, he⟩ := ih
    have hc : ∀ r : @Quiver.Hom (Quiver.Symmetrify (LatticeSeed I Λ)) _ t u,
        (CategoryTheory.Quotient.functor TrivialHomRel).map ((CategoryTheory.Quotient.functor
          (@Quiver.FreeGroupoid.redStep (LatticeSeed I Λ) _)).map (Quiver.Path.cons p r)) =
        isoClass e ≫
        (CategoryTheory.Quotient.functor TrivialHomRel).map
          ((CategoryTheory.Quotient.functor
            (@Quiver.FreeGroupoid.redStep (LatticeSeed I Λ) _)).map (Quiver.Hom.toPath r)) :=
      fun r => by
        rw [he]
        rfl
    rcases q with q | q
    · cases q with
      | mutate k hk => exact absurd (frozen_of_iso hs e k) hk
      | iso e' => exact ⟨isoTrans e e', (isoClass_trans hs e e').symm.trans (hc _).symm⟩
    · cases q with
      | mutate k hk => exact absurd (frozen_of_iso hs e k) hk
      | iso e' =>
        refine ⟨isoTrans e (isoSymm e'), (isoClass_trans hs e (isoSymm e')).symm.trans
          (Eq.trans ?_ (hc _).symm)⟩
        exact congrArg (isoClass e ≫ ·)
          (isoClass_symm_eq (frozen_of_iso (frozen_of_iso hs e) (isoSymm e')) e')

/-- The permutation of the vertices under an isomorphism of seeds with all vertices frozen. -/
theorem permFunctor_map_isoClass {s t : LatticeSeed I Λ} (hs : ∀ a, a ∈ s.frozen) (e : s.Iso t) :
    permFunctor.map (isoClass e) = e.σ := by
  have h := Prefunctor.congr_hom (Quiver.FreeGroupoid.lift_spec permPrefunctor)
    (ClusterStep.iso e : s.ClusterStep t)
  rw [Quiver.homOfEq_rfl] at h
  refine (show permFunctor.map (isoClass e) = permPrefunctor.map
    (ClusterStep.iso e : s.ClusterStep t) from h).trans ?_
  exact if_pos hs

/-- The action of the cluster modular group of a seed on its vertices, trivial by definition if not
all vertices are frozen. -/
def toPerm (s : LatticeSeed I Λ) : s.ClusterModularGroup →* Equiv.Perm I where
  toFun f := permFunctor.map f.hom
  map_one' := permFunctor.map_id _
  map_mul' f g := permFunctor.map_comp g.hom f.hom

/-- If all vertices are frozen, the action of the cluster modular group on them is faithful. -/
theorem toPerm_injective {s : LatticeSeed I Λ} (hs : ∀ a, a ∈ s.frozen) :
    Function.Injective (toPerm s) := by
  refine (injective_iff_map_eq_one _).2 fun f hf => Iso.ext ?_
  obtain ⟨e, he⟩ := exists_isoClass_eq hs f.hom
  have h1 : e.σ = 1 := by
    rw [← permFunctor_map_isoClass hs e, he]
    exact hf
  exact he.symm.trans (isoClass_eq_id hs e h1)

/-- If all vertices are frozen, the cluster modular group acts on them through the symmetries of the
seed, and every symmetry occurs. -/
theorem range_toPerm {s : LatticeSeed I Λ} (hs : ∀ a, a ∈ s.frozen) :
    (toPerm s).range = symmetryGroup s := by
  ext σ
  constructor
  · rintro ⟨f, rfl⟩
    obtain ⟨e, he⟩ := exists_isoClass_eq hs f.hom
    have h1 : toPerm s f = e.σ := by
      rw [← permFunctor_map_isoClass hs e, he]
      rfl
    rw [h1]
    exact ⟨e.frozen_iff, e.d_eq, e.form_eq⟩
  · intro h
    exact ⟨(Groupoid.isoEquivHom _ _).symm (isoClass ⟨σ, h.1, h.2.1, h.2.2⟩),
      permFunctor_map_isoClass hs _⟩

/-- The cluster modular group of a seed with all vertices frozen is the group of its symmetries. -/
def clusterModularGroupEquiv {s : LatticeSeed I Λ} (hs : ∀ a, a ∈ s.frozen) :
    s.ClusterModularGroup ≃* symmetryGroup s :=
  (MonoidHom.ofInjective (toPerm_injective hs)).trans (MulEquiv.subgroupCongr (range_toPerm hs))

/-- The cluster modular group of a seed with three frozen vertices in cyclic order has three
elements. -/
theorem card_clusterModularGroup_of_cyclic {s : LatticeSeed I Λ} (hs : ∀ a, a ∈ s.frozen)
    (e : Fin 3 ≃ I) {c : ℚ} (hc : c ≠ 0)
    (hform : ∀ a, s.form (s.basis (e a)) (s.basis (e (a + 1))) = c) (hd : ∀ a b, s.d a = s.d b) :
    Nat.card s.ClusterModularGroup = 3 := by
  have h0 : ∀ x, s.form x x = 0 := fun x => by linarith [s.form_skew x x]
  have h2 : ∀ a, s.form (s.basis (e a)) (s.basis (e (a + 2))) = -c := fun a => by
    have h := hform (a + 2)
    rw [show a + 2 + 1 = a by omega] at h
    rw [s.form_skew, h]
  have h3 : ∀ a b : Fin 3, b = a ∨ b = a + 1 ∨ b = a + 2 := by decide
  have hiff : ∀ a b, s.form (s.basis (e a)) (s.basis (e b)) = c → b = a + 1 := fun a b h => by
    rcases h3 a b with rfl | rfl | rfl
    · exact absurd ((h0 _).symm.trans h).symm hc
    · rfl
    · exact absurd (by linarith [h2 a]) hc
  have hstep : ∀ σ ∈ symmetryGroup s, ∀ a, e.symm (σ (e (a + 1))) = e.symm (σ (e a)) + 1 :=
    fun σ hσ a => hiff _ _ (by
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, hσ.2.2, hform])
  have hbij : Function.Bijective fun σ : symmetryGroup s => e.symm (σ.1 (e 0)) := by
    constructor
    · rintro ⟨σ, hσ⟩ ⟨τ, hτ⟩ h
      replace h : e.symm (σ (e 0)) = e.symm (τ (e 0)) := h
      have h1 : e.symm (σ (e 1)) = e.symm (τ (e 1)) := by
        rw [show (1 : Fin 3) = 0 + 1 from rfl, hstep σ hσ, hstep τ hτ, h]
      have h2 : e.symm (σ (e 2)) = e.symm (τ (e 2)) := by
        rw [show (2 : Fin 3) = 1 + 1 from rfl, hstep σ hσ, hstep τ hτ, h1]
      refine Subtype.ext (Equiv.ext fun i => ?_)
      obtain ⟨j, rfl⟩ := e.surjective i
      refine e.symm.injective ?_
      fin_cases j
      exacts [h, h1, h2]
    · intro k
      refine ⟨⟨(e.symm.trans (Equiv.addRight k)).trans e, fun a => iff_of_true (hs _) (hs _),
        fun a => hd _ _, fun i j => ?_⟩, by simp⟩
      obtain ⟨a, rfl⟩ := e.surjective i
      obtain ⟨b, rfl⟩ := e.surjective j
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.coe_addRight]
      rcases h3 a b with rfl | rfl | rfl
      · rw [h0, h0]
      · rw [add_right_comm, hform, hform]
      · rw [add_right_comm, h2, h2]
  rw [Nat.card_congr (clusterModularGroupEquiv hs).toEquiv, Nat.card_eq_of_bijective _ hbij,
    Nat.card_eq_fintype_card, Fintype.card_fin]

end ComplementaryLemmas.FrozenSeed
