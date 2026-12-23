/-
The standard embeddings of planes in terms of their components.
-/
import Canon.FactorizationHomology.Coefficient
import Canon.Lemmas.FactorizationHomology.PlaneProduct
import Canon.Lemmas.InfinityCat.OperadicNerveTuple

/-!
# The standard embeddings of planes as tuples

The embeddings of one, two and three planes in two planes that occur in the axioms of a balanced
braided monoidal category are tuples of members and of composites of members with the
multiplication, the unit or a rotation.

* `Disk2Op.toHom_mulLeftMap`, `Disk2Op.toHom_mulRightMap`, `Disk2Op.toHom_swapMap`,
  `Disk2Op.toHom_unitLeftMap`, `Disk2Op.toHom_unitRightMap`, `Disk2Op.toHom_turn_two`.
-/

universe u

open CategoryTheory InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Disk2Op

variable {l m n : ℕ}

private theorem eq_tuple {f : Fin n → (planes.{u} m ⟶ planes 1)} {g : planes.{u} m ⟶ planes n}
    (hg : ∀ j, g ≫ Fam.memberHom (planes n) j = f j) : g = Fam.Hom.tuple (Y := planes n) f :=
  Fam.Hom.eq_tuple (fun i j j' h h' => by
    rw [← hg, ← Fam.Hom.index_eq_some_iff] at h h'
    exact Option.some.inj (h.symm.trans h')) hg

private theorem memberHom_planes_one : Fam.memberHom (planes.{u} 1) 0 = 𝟙 _ := by
  refine Subtype.ext (funext fun i => ?_)
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact Fam.memberHom_apply_self _ _

private theorem tuple_memberHom_apply {σ : Fin l → Fin m} (hσ : Function.Injective σ) (i : Fin l) :
    (Fam.Hom.tuple (Y := planes l) fun i => Fam.memberHom (planes.{u} m) (σ i)).1 (σ i) =
      Sum.inr ⟨i, 𝟙 _⟩ := by
  have h : Fam.Hom.tupleIndex (Y := planes l) (fun i => Fam.memberHom (planes.{u} m) (σ i)) (σ i) =
      some i := (Fam.Hom.tupleIndex_eq_some_iff fun i j j' h h' => by
    rw [Fam.index_memberHom] at h h'
    split_ifs at h h' with e e'
    exact hσ (e.symm.trans e')).2 ((Fam.index_memberHom _ _ _).trans (if_pos rfl))
  refine (Fam.tupleComponent_of_some _ h).trans ?_
  rw [Fam.memberHom_apply_self]
  rfl

private theorem tuple_memberHom_apply_of_notMem {σ : Fin l → Fin m} {i : Fin m}
    (h : ∀ i', i ≠ σ i') :
    (Fam.Hom.tuple (Y := planes l) fun i => Fam.memberHom (planes.{u} m) (σ i)).1 i =
      Sum.inl PUnit.unit := by
  refine Fam.tupleComponent_of_none _ (dif_neg fun ⟨i', e⟩ => ?_)
  rw [Fam.index_memberHom, if_neg (h i')] at e
  exact Option.some_ne_none _ e.symm

private theorem toHom_comp_memberHom (f : PlanesEmbedding m n) {j : Fin n} {σ : Fin l → Fin m}
    (hσ : Function.Injective σ) (hj : ∀ i, f.index i = j ↔ ∃ i', i = σ i') {g : PlanesEmbedding l 1}
    (hg : ∀ i, g.map i = f.map (σ i)) : f.toHom.{u} ≫ Fam.memberHom (planes n) j =
      Fam.Hom.tuple (Y := planes l) (fun i => Fam.memberHom (planes m) (σ i)) ≫ g.toHom := by
  refine Subtype.ext (funext fun i => ?_)
  rw [Fam.comp_apply, Fam.comp_apply]
  by_cases h : f.index i = j
  · obtain ⟨i, rfl⟩ := (hj i).1 h
    subst h
    rw [tuple_memberHom_apply hσ]
    refine (Fam.compComponent_inr_of_eq_inr _ (Fam.memberHom_apply_self _ _)).trans
      (Eq.trans ?_ (Fam.compComponent_inr_of_eq_inr _ rfl).symm)
    rw [Category.comp_id, Category.id_comp]
    exact congrArg Sum.inr (Sigma.ext (Subsingleton.elim _ _) (heq_of_eq
      (Surface.planeHom_congr (hg i).symm (f.smooth _) (f.injective_map _) (f.det_pos _)
        (g.smooth _) (g.injective_map _) (g.det_pos _))))
  · rw [tuple_memberHom_apply_of_notMem fun i' e => h ((hj i).2 ⟨i', e⟩), Fam.compComponent_inl]
    exact Fam.compComponent_inr_of_eq_inl _ (Fam.memberHom_apply_of_ne _ h)

private theorem tuple_one (f : planes.{u} m ⟶ planes 1) :
    Fam.Hom.tuple (Y := planes 1) (fun _ => f) = f :=
  (eq_tuple fun j => by rw [Subsingleton.elim j 0, memberHom_planes_one, Category.comp_id]).symm

private theorem toHom_comp_memberHom_one (f : PlanesEmbedding m n) {j : Fin n} {i : Fin m}
    (hj : ∀ i', f.index i' = j ↔ i' = i) {g : PlanesEmbedding 1 1} (hg : g.map 0 = f.map i) :
    f.toHom.{u} ≫ Fam.memberHom (planes n) j = Fam.memberHom (planes m) i ≫ g.toHom := by
  rw [toHom_comp_memberHom f (σ := fun _ : Fin 1 => i) (Function.injective_of_subsingleton _)
    (fun i' => (hj i').trans ⟨fun h => ⟨0, h⟩, fun ⟨_, h⟩ => h⟩) (g := g)
    fun i' => by rw [Subsingleton.elim i' 0, hg], tuple_one]

private theorem toHom_comp_memberHom_id (f : PlanesEmbedding m n) {j : Fin n} {i : Fin m}
    (hj : ∀ i', f.index i' = j ↔ i' = i) (hf : f.map i = id) :
    f.toHom.{u} ≫ Fam.memberHom (planes n) j = Fam.memberHom (planes m) i := by
  rw [toHom_comp_memberHom_one f hj (g := .refl 1) hf.symm, PlanesEmbedding.toHom_refl,
    Category.comp_id]

private theorem toHom_comp_memberHom_two (f : PlanesEmbedding m n) {j : Fin n} {i i' : Fin m}
    (hi : i ≠ i') (hj : ∀ l, f.index l = j ↔ l = i ∨ l = i') {g : PlanesEmbedding 2 1}
    (hg : g.map 0 = f.map i) (hg' : g.map 1 = f.map i') :
    f.toHom.{u} ≫ Fam.memberHom (planes n) j = Fam.Hom.tuple (Y := planes 2)
      ![Fam.memberHom (planes m) i, Fam.memberHom (planes m) i'] ≫ g.toHom := by
  rw [toHom_comp_memberHom f (σ := ![i, i']) (g := g) ?_ ?_ (Fin.forall_fin_two.2 ⟨hg, hg'⟩)]
  · exact congrArg (fun F => Fam.Hom.tuple (Y := planes 2) F ≫ g.toHom)
      (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
  · exact List.nodup_ofFn.1 (by simpa using hi)
  · exact fun l => (hj l).trans (Fin.exists_fin_two (p := fun i' => l = ![_, _] i')).symm

private theorem toHom_comp_memberHom_zero (f : PlanesEmbedding m n) {j : Fin n}
    (hj : ∀ i, f.index i ≠ j) (g : PlanesEmbedding 0 1) :
    f.toHom.{u} ≫ Fam.memberHom (planes n) j =
      Fam.Hom.tuple (Y := planes 0) (fun j => j.elim0) ≫ g.toHom := by
  rw [toHom_comp_memberHom f (σ := Fin.elim0) (g := g) (fun i => i.elim0)
    (fun i => ⟨fun h => absurd h (hj i), fun ⟨i', _⟩ => i'.elim0⟩) fun i => i.elim0]
  exact congrArg (fun F => Fam.Hom.tuple (Y := planes 0) F ≫ g.toHom) (funext fun i => i.elim0)

theorem toHom_mulLeftMap : mulLeftMap.toHom.{u} = Fam.Hom.tuple (Y := planes 2)
    ![Fam.Hom.tuple (Y := planes 2) ![Fam.memberHom (planes 3) 0, Fam.memberHom (planes 3) 1] ≫
      mulMap.toHom, Fam.memberHom (planes 3) 2] :=
  eq_tuple (Fin.forall_fin_two.2
    ⟨toHom_comp_memberHom_two mulLeftMap (by decide) (by decide) rfl rfl,
      toHom_comp_memberHom_id mulLeftMap (by decide) PlaneMap.prod_id⟩)

theorem toHom_mulRightMap : mulRightMap.toHom.{u} = Fam.Hom.tuple (Y := planes 2)
    ![Fam.memberHom (planes 3) 0, Fam.Hom.tuple (Y := planes 2)
      ![Fam.memberHom (planes 3) 1, Fam.memberHom (planes 3) 2] ≫ mulMap.toHom] :=
  eq_tuple (Fin.forall_fin_two.2
    ⟨toHom_comp_memberHom_id mulRightMap (by decide) PlaneMap.prod_id,
      toHom_comp_memberHom_two mulRightMap (by decide) (by decide) rfl rfl⟩)

theorem toHom_swapMap : swapMap.toHom.{u} = Fam.Hom.tuple (Y := planes 2)
    ![Fam.memberHom (planes 2) 1, Fam.memberHom (planes 2) 0] :=
  eq_tuple (Fin.forall_fin_two.2
    ⟨toHom_comp_memberHom_id swapMap (by decide) PlaneMap.prod_id,
      toHom_comp_memberHom_id swapMap (by decide) PlaneMap.prod_id⟩)

theorem toHom_unitLeftMap : unitLeftMap.toHom.{u} = Fam.Hom.tuple (Y := planes 2)
    ![Fam.Hom.tuple (Y := planes 0) (fun j => j.elim0) ≫ unitMap.toHom, 𝟙 (planes 1)] :=
  eq_tuple (Fin.forall_fin_two.2
    ⟨toHom_comp_memberHom_zero unitLeftMap (by decide) _,
      (toHom_comp_memberHom_id unitLeftMap (by decide) PlaneMap.prod_id).trans
        memberHom_planes_one⟩)

theorem toHom_unitRightMap : unitRightMap.toHom.{u} = Fam.Hom.tuple (Y := planes 2)
    ![𝟙 (planes 1), Fam.Hom.tuple (Y := planes 0) (fun j => j.elim0) ≫ unitMap.toHom] :=
  eq_tuple (Fin.forall_fin_two.2
    ⟨(toHom_comp_memberHom_id unitRightMap (by decide) PlaneMap.prod_id).trans
      memberHom_planes_one, toHom_comp_memberHom_zero unitRightMap (by decide) _⟩)

theorem toHom_turn_two (θ : ℝ) : (turn 2 θ).toHom.{u} = Fam.Hom.tuple (Y := planes 2)
    ![Fam.memberHom (planes 2) 0 ≫ (turn 1 θ).toHom,
      Fam.memberHom (planes 2) 1 ≫ (turn 1 θ).toHom] :=
  eq_tuple (Fin.forall_fin_two.2
    ⟨toHom_comp_memberHom_one (turn 2 θ) (fun _ => Iff.rfl) rfl,
      toHom_comp_memberHom_one (turn 2 θ) (fun _ => Iff.rfl) rfl⟩)

end FactorizationHomology.Disk2Op

end
