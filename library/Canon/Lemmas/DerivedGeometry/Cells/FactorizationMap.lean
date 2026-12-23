import Canon.Lemmas.DerivedGeometry.Cells.Factorization

/-!
# Functoriality of the factorisation by cell extensions

A commutative square from `f : B ⟶ C` to `f' : B' ⟶ C'` sends the cell of an element and a cycle
to the cell of their images. This makes the factorisation of `Cells.Factorization` a strict
functor on arrows.

* `DerivedGeometry.CellExtension.Factorization.map`: the map of extensions given by a square.
* `DerivedGeometry.CellExtension.Factorization.map_id`, `map_comp`: functoriality.
-/

universe u

open CategoryTheory

namespace DerivedGeometry.CellExtension.Factorization

attribute [local instance] CellExtension.order

variable {k : Type u} [CommRing k] [Algebra ℚ k] {B C B' C' : CommDGAlgCat.{u} k}
  (f : B ⟶ C) (f' : B' ⟶ C') (u : B ⟶ B') (v : C ⟶ C') (h : u ≫ f' = f ≫ v)

variable {f f' v} in
/-- The image of a cell under a map of stages. -/
noncomputable def cellMap {m : ℕ} (φ : ((tower f).stage m).R ⟶ ((tower f').stage m).R)
    (hφ : φ ≫ ((tower f').stage m).state = ((tower f).stage m).state ≫ v) (p : ((tower f).cells m).Index) :
    ((tower f').cells m).Index :=
  cell f' ⟨v.hom.toAlgHom p.1.1.1, v.hom.map_mem p.1.1.2⟩ (φ.hom.toAlgHom p.1.2)
    (φ.hom.map_mem p.2.1)
    ((φ.hom.map_d p.1.2).symm.trans ((congrArg _ p.2.2.1).trans (map_zero _)))
    ((congrArg (fun F : ((tower f).stage m).R ⟶ C' => F.hom.toAlgHom p.1.2) hφ).trans
      ((congrArg v.hom.toAlgHom p.2.2.2).trans (v.hom.map_d _)))

variable {f f' v} in
/-- The values on the cells of the map of the next stages. -/
noncomputable def nextValue {m : ℕ} (φ : ((tower f).stage m).R ⟶ ((tower f').stage m).R)
    (hφ : φ ≫ ((tower f').stage m).state = ((tower f).stage m).state ≫ v) (p : ((tower f).cells m).Index) :
    ((tower f').cells m).total.obj.carrier :=
  ((tower f').cells m).gen (cellMap φ hφ p)

variable {f f' v} in
theorem nextValue_mem {m : ℕ} (φ : ((tower f).stage m).R ⟶ ((tower f').stage m).R)
    (hφ : φ ≫ ((tower f').stage m).state = ((tower f).stage m).state ≫ v) (p : ((tower f).cells m).Index) :
    nextValue φ hφ p ∈
      ((tower f').cells m).total.obj.deg (((tower f).cells m).degree p : ℤ) :=
  ((tower f').cells m).gen_mem (cellMap φ hφ p)

variable {f f' v} in
/-- The map of the next stages given by a map of stages. -/
noncomputable def nextMap {m : ℕ} (φ : ((tower f).stage m).R ⟶ ((tower f').stage m).R)
    (hφ : φ ≫ ((tower f').stage m).state = ((tower f).stage m).state ≫ v) :
    ((tower f).cells m).total ⟶ ((tower f').cells m).total :=
  lift (E := (tower f).cells m) (φ ≫ ((tower f').cells m).incl) (nextValue_mem φ hφ) fun p =>
    ((tower f').d_gen m (cellMap φ hφ p)).trans
      (extend_coeff (E := (tower f).cells m) (φ ≫ ((tower f').cells m).incl)
        (nextValue_mem φ hφ) p.1.2).symm

variable {f f' v} in
theorem nextMap_incl {m : ℕ} (φ : ((tower f).stage m).R ⟶ ((tower f').stage m).R)
    (hφ : φ ≫ ((tower f').stage m).state = ((tower f).stage m).state ≫ v) (a : ((tower f).stage m).R.obj.carrier) :
    (nextMap φ hφ).hom.toAlgHom (((tower f).cells m).incl.hom.toAlgHom a) =
      ((tower f').cells m).incl.hom.toAlgHom (φ.hom.toAlgHom a) :=
  extend_coeff (E := (tower f).cells m) (φ ≫ ((tower f').cells m).incl)
    (nextValue_mem φ hφ) a

variable {f f' v} in
theorem nextMap_gen {m : ℕ} (φ : ((tower f).stage m).R ⟶ ((tower f').stage m).R)
    (hφ : φ ≫ ((tower f').stage m).state = ((tower f).stage m).state ≫ v) (p : ((tower f).cells m).Index) :
    (nextMap φ hφ).hom.toAlgHom (((tower f).cells m).gen p) = nextValue φ hφ p :=
  extend_gen (E := (tower f).cells m) (φ ≫ ((tower f').cells m).incl)
    (nextValue_mem φ hφ) p

variable {f f' v} in
theorem nextMap_q {m : ℕ} (φ : ((tower f).stage m).R ⟶ ((tower f').stage m).R)
    (hφ : φ ≫ ((tower f').stage m).state = ((tower f).stage m).state ≫ v) :
    nextMap φ hφ ≫ ((tower f').stage (m + 1)).state = ((tower f).stage (m + 1)).state ≫ v := by
  refine hom_ext (E := (tower f).cells m)
    (ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun a => ?_))) fun p => ?_
  · show ((tower f').stage (m + 1)).state.hom.toAlgHom
        ((nextMap φ hφ).hom.toAlgHom (((tower f).cells m).incl.hom.toAlgHom a)) =
      v.hom.toAlgHom
        (((tower f).stage (m + 1)).state.hom.toAlgHom (((tower f).cells m).incl.hom.toAlgHom a))
    rw [next_state_incl f m a, nextMap_incl]
    exact (next_state_incl f' m _).trans
      (congrArg (fun F : ((tower f).stage m).R ⟶ C' => F.hom.toAlgHom a) hφ)
  · show ((tower f').stage (m + 1)).state.hom.toAlgHom
        ((nextMap φ hφ).hom.toAlgHom (((tower f).cells m).gen p)) =
      v.hom.toAlgHom (((tower f).stage (m + 1)).state.hom.toAlgHom (((tower f).cells m).gen p))
    rw [next_state_gen f m p, nextMap_gen]
    exact next_state_gen f' m _

/-- The maps of stages given by a square. -/
noncomputable def stageMapAux : ∀ m : ℕ,
    {φ : ((tower f).stage m).R ⟶ ((tower f').stage m).R // φ ≫ ((tower f').stage m).state = ((tower f).stage m).state ≫ v}
  | 0 => ⟨u, h⟩
  | m + 1 => ⟨nextMap (stageMapAux m).1 (stageMapAux m).2,
      nextMap_q (stageMapAux m).1 (stageMapAux m).2⟩

/-- The map of stages given by a square. -/
noncomputable def stageMap (m : ℕ) : ((tower f).stage m).R ⟶ ((tower f').stage m).R :=
  (stageMapAux f f' u v h m).1

/-- The map of stages commutes with the maps to the targets. -/
theorem stageMap_q (m : ℕ) :
    stageMap f f' u v h m ≫ ((tower f').stage m).state = ((tower f).stage m).state ≫ v :=
  (stageMapAux f f' u v h m).2

theorem stageMap_succ_incl (m : ℕ) (a : ((tower f).stage m).R.obj.carrier) :
    (stageMap f f' u v h (m + 1)).hom.toAlgHom (((tower f).cells m).incl.hom.toAlgHom a) =
      ((tower f').cells m).incl.hom.toAlgHom ((stageMap f f' u v h m).hom.toAlgHom a) :=
  extend_coeff (E := (tower f).cells m) _
    (nextValue_mem (stageMapAux f f' u v h m).1 (stageMapAux f f' u v h m).2) a

theorem stageMap_succ_gen (m : ℕ) (p : ((tower f).cells m).Index) :
    (stageMap f f' u v h (m + 1)).hom.toAlgHom (((tower f).cells m).gen p) =
      ((tower f').cells m).gen
        (cellMap (stageMap f f' u v h m) (stageMap_q f f' u v h m) p) :=
  nextMap_gen (stageMapAux f f' u v h m).1 (stageMapAux f f' u v h m).2 p

/-- The values on the generators of the map of extensions given by a square. -/
noncomputable def mapValue (p : (extension f).Index) : (extension f').total.obj.carrier :=
  (extension f').gen ⟨p.1, cellMap (stageMap f f' u v h p.1) (stageMap_q f f' u v h p.1) p.2⟩

theorem mapValue_mem (p : (extension f).Index) :
    mapValue f f' u v h p ∈ (extension f').total.obj.deg ((extension f).degree p : ℤ) :=
  CellExtension.gen_mem (extension f')
    ⟨p.1, cellMap (stageMap f f' u v h p.1) (stageMap_q f f' u v h p.1) p.2⟩

theorem extend_mapValue_emb (m : ℕ) (x : ((tower f).stage m).R.obj.carrier) :
    extend (E := extension f) (u ≫ (extension f').incl) (mapValue_mem f f' u v h) ((tower f).emb m x) =
      (tower f').emb m ((stageMap f f' u v h m).hom.toAlgHom x) := by
  let ev : (tower f).target.obj.carrier →ₐ[k] (extension f').total.obj.carrier :=
    extend (E := extension f) (u ≫ (extension f').incl) (mapValue_mem f f' u v h)
  show ev ((tower f).emb m x) = _
  induction m with
  | zero => exact extend_coeff (E := extension f) _ (mapValue_mem f f' u v h) x
  | succ m ih =>
    refine DFunLike.congr_fun (algHom_ext (E := (tower f).cells m)
      (φ := ev.comp ((tower f).emb (m + 1)))
      (ψ := ((tower f').emb (m + 1)).comp (stageMap f f' u v h (m + 1)).hom.toAlgHom)
      (fun a => ?_) fun p => ?_) x
    · exact ((congrArg ev ((tower f).emb_succ_incl m a)).trans (ih a)).trans
        ((congrArg ((tower f').emb (m + 1)) (stageMap_succ_incl f f' u v h m a)).trans
          ((tower f').emb_succ_incl m _)).symm
    · exact ((congrArg ev ((tower f).emb_succ_gen m p)).trans
        (extend_gen (E := extension f) _ (mapValue_mem f f' u v h) (⟨m, p⟩ : (tower f).Index))).trans
        ((congrArg ((tower f').emb (m + 1)) (stageMap_succ_gen f f' u v h m p)).trans
          ((tower f').emb_succ_gen m _)).symm

/-- The map of extensions given by a square. -/
noncomputable def map : (extension f).total ⟶ (extension f').total :=
  lift (E := extension f) (u ≫ (extension f').incl) (mapValue_mem f f' u v h) fun p =>
    (CellExtension.d_gen (extension f')
      ⟨p.1, cellMap (stageMap f f' u v h p.1) (stageMap_q f f' u v h p.1) p.2⟩).trans
      (extend_mapValue_emb f f' u v h p.1 p.2.1.2).symm

/-- The map of extensions restricts to the given map. -/
theorem incl_map : (extension f).incl ≫ map f f' u v h = u ≫ (extension f').incl :=
  incl_lift (E := extension f) _ (mapValue_mem f f' u v h) _

theorem map_gen (p : (extension f).Index) :
    (map f f' u v h).hom.toAlgHom ((extension f).gen p) = mapValue f f' u v h p :=
  lift_gen (E := extension f) _ (mapValue_mem f f' u v h) _ p

/-- The map of extensions lies over the given map of targets. -/
theorem map_proj : map f f' u v h ≫ proj f' = proj f ≫ v := by
  refine hom_ext (E := extension f) ?_ fun p => ?_
  · rw [← Category.assoc, incl_map, Category.assoc, incl_proj, h, ← Category.assoc, incl_proj]
  · exact ((congrArg (proj f').hom.toAlgHom (map_gen f f' u v h p)).trans (proj_gen f' _)).trans
      (congrArg v.hom.toAlgHom (proj_gen f p)).symm

/-- Cells with the same element and the same cycle are equal. -/
theorem cell_ext {m : ℕ} {p q : ((tower f).cells m).Index} (h₁ : p.1.1.1 = q.1.1.1)
    (h₂ : p.1.2 = q.1.2) : p = q :=
  Subtype.ext (Prod.ext (Subtype.ext h₁) h₂)

theorem stageMap_id (h : 𝟙 B ≫ f = f ≫ 𝟙 C) (m : ℕ) :
    stageMap f f (𝟙 B) (𝟙 C) h m = 𝟙 _ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    refine hom_ext (E := (tower f).cells m)
      (ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun a => ?_))) fun p => ?_
    · exact (stageMap_succ_incl f f _ _ h m a).trans
        (congrArg _ (congrArg (fun F : ((tower f).stage m).R ⟶ ((tower f).stage m).R => F.hom.toAlgHom a) ih))
    · exact (stageMap_succ_gen f f _ _ h m p).trans (congrArg _ (cell_ext f rfl
        (congrArg (fun F : ((tower f).stage m).R ⟶ ((tower f).stage m).R => F.hom.toAlgHom p.1.2) ih)))

/-- The identity square gives the identity. -/
theorem map_id (h : 𝟙 B ≫ f = f ≫ 𝟙 C) : map f f (𝟙 B) (𝟙 C) h = 𝟙 _ := by
  refine hom_ext (E := extension f) ?_ fun p => ?_
  · rw [incl_map, Category.id_comp, Category.comp_id]
  · obtain ⟨m, p⟩ := p
    exact (map_gen f f _ _ h ⟨m, p⟩).trans (congrArg (fun q => (extension f).gen ⟨m, q⟩)
      (cell_ext f (q := p) rfl (congrArg (fun F : ((tower f).stage m).R ⟶ ((tower f).stage m).R =>
        F.hom.toAlgHom p.1.2) (stageMap_id f h m))))

variable {B'' C'' : CommDGAlgCat.{u} k} (f'' : B'' ⟶ C'') (u' : B' ⟶ B'') (v' : C' ⟶ C'')
  (h' : u' ≫ f'' = f' ≫ v') (h'' : (u ≫ u') ≫ f'' = f ≫ v ≫ v')

theorem stageMap_comp (m : ℕ) :
    stageMap f f'' (u ≫ u') (v ≫ v') h'' m =
      stageMap f f' u v h m ≫ stageMap f' f'' u' v' h' m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    refine hom_ext (E := (tower f).cells m)
      (ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun a => ?_))) fun p => ?_
    · exact ((stageMap_succ_incl f f'' _ _ h'' m a).trans
        (congrArg _ (congrArg (fun F : ((tower f).stage m).R ⟶ ((tower f'').stage m).R => F.hom.toAlgHom a)
          ih))).trans
        ((congrArg (stageMap f' f'' u' v' h' (m + 1)).hom.toAlgHom
          (stageMap_succ_incl f f' u v h m a)).trans
          (stageMap_succ_incl f' f'' u' v' h' m _)).symm
    · exact ((stageMap_succ_gen f f'' _ _ h'' m p).trans (congrArg _ (cell_ext f''
        (q := cellMap (stageMap f' f'' u' v' h' m) (stageMap_q f' f'' u' v' h' m)
          (cellMap (stageMap f f' u v h m) (stageMap_q f f' u v h m) p)) rfl
        (congrArg (fun F : ((tower f).stage m).R ⟶ ((tower f'').stage m).R => F.hom.toAlgHom p.1.2) ih)))).trans
        ((congrArg (stageMap f' f'' u' v' h' (m + 1)).hom.toAlgHom
          (stageMap_succ_gen f f' u v h m p)).trans
          (stageMap_succ_gen f' f'' u' v' h' m _)).symm

/-- The maps given by squares compose. -/
theorem map_comp :
    map f f'' (u ≫ u') (v ≫ v') h'' = map f f' u v h ≫ map f' f'' u' v' h' := by
  refine hom_ext (E := extension f) ?_ fun p => ?_
  · rw [incl_map, ← Category.assoc (extension f).incl, incl_map, Category.assoc u (extension f').incl,
      incl_map, Category.assoc]
  · obtain ⟨m, p⟩ := p
    exact ((map_gen f f'' _ _ h'' ⟨m, p⟩).trans (congrArg (fun q => (extension f'').gen ⟨m, q⟩)
      (cell_ext f''
        (q := cellMap (stageMap f' f'' u' v' h' m) (stageMap_q f' f'' u' v' h' m)
          (cellMap (stageMap f f' u v h m) (stageMap_q f f' u v h m) p)) rfl
        (congrArg (fun F : ((tower f).stage m).R ⟶ ((tower f'').stage m).R => F.hom.toAlgHom p.1.2)
          (stageMap_comp f f' u v h f'' u' v' h' h'' m))))).trans
      ((congrArg (map f' f'' u' v' h').hom.toAlgHom (map_gen f f' u v h ⟨m, p⟩)).trans
        (map_gen f' f'' u' v' h' _)).symm

end DerivedGeometry.CellExtension.Factorization
