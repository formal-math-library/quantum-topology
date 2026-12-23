/-
The cube of a tangle diagram is the cube of its resolutions tensored with the orientation cube.
-/
import Canon.Khovanov.ArcAlgebra.TangleComplex
import Canon.Khovanov.OrientationCube
import Canon.Lemmas.Khovanov.OrderingPerm

/-!
# The cube of a tangle diagram and the orientation cube

Khovanov makes the commutative cube `V_D` of the resolutions of a tangle diagram anticommute by
tensoring it with the orientation cube `E_I`, whose structure maps put the new crossing first in an
ordering.  The library writes the signs of the increasing orderings instead.  Here the cube of the
library is proved to be the tensor product: its object at a set `T` of crossings has the universal
property of `V_D(T) ⊗ E(T)`, and its edges are the tensor products of the saddles with the maps
`x ↦ ax`.

## Main definitions

* `Checks.KhovanovTangleCube.IsTensorCube`: the tensor products of a cube with the orientation cube.

## Main results

* `Checks.KhovanovTangleCube.mk_cons_increasing`: the sign by which putting `a` first differs from
  the increasing ordering.
* `Checks.KhovanovTangleCube.exists_isTensorCube`: the cube of the library is `V_D ⊗ E_I`.
* `Checks.KhovanovTangleCube.nonempty_tangleComplex_iso`: every tensor product gives the complex
  `F(D)` of the library.
-/

open CategoryTheory TangleB KhovanovB KhovanovArc RightGradedModuleCat

namespace Checks.KhovanovTangleCube

universe u

section Ordering

variable {I : Type u} [LinearOrder I]

/-- The increasing ordering of a finite set. -/
def increasing (T : Finset I) : SetOrdering T :=
  ⟨Finset.univ.sort, Finset.sort_nodup _ _, fun t => (Finset.mem_sort _).2 (Finset.mem_univ t)⟩

/-- In the orientation group, the increasing ordering of `T` with a new element `a` put first is
minus one to the number of elements of `T` before `a` times the increasing ordering. -/
theorem mk_cons_increasing (T : Finset I) (a : I) (ha : a ∉ T) :
    OrientationGroup.mk ((increasing T).cons ha) =
      (-1 : ℤ) ^ (T.filter (· < a)).card • OrientationGroup.mk (increasing (insert a T)) := by
  have hinc : ∀ S : Finset I, (increasing S).1.Pairwise (· < ·) := fun S =>
    (Finset.sortedLT_sort _).pairwise
  obtain ⟨l₁, l₂, h⟩ := List.append_of_mem
    ((increasing (insert a T)).2.2 ⟨a, Finset.mem_insert_self a T⟩)
  have hs := h ▸ hinc (insert a T)
  have hn := h ▸ (increasing (insert a T)).2.1
  have hm : ∀ t, t ∈ l₁ ++ _ :: l₂ := h ▸ (increasing (insert a T)).2.2
  rw [List.pairwise_append, List.pairwise_cons] at hs
  have hn' := List.nodup_middle.1 hn
  have hi : Function.Injective (insertIncl T a) := fun s t h =>
    Subtype.ext (congrArg (fun x : {i // i ∈ insert a T} => x.1) h)
  have hT : (increasing T).1.map (insertIncl T a) = l₁ ++ l₂ := by
    refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun x y _ _ h h' => absurd h' h.not_gt)
      ((hinc T).map _ fun _ _ h => h)
      (List.pairwise_append.2 ⟨hs.1, hs.2.1.2, fun x hx y hy =>
        hs.2.2 x hx y (List.mem_cons_of_mem _ hy)⟩)
      ((List.perm_ext_iff_of_nodup ((increasing T).2.1.map hi) (List.nodup_cons.1 hn').2).2
        fun t => ?_)
    have ht : t ∈ l₁ ++ l₂ ↔ t.1 ≠ a := by
      refine ⟨fun h' e => (List.nodup_cons.1 hn').1 ?_, fun e => ?_⟩
      · exact (Subtype.ext e : t = ⟨a, Finset.mem_insert_self a T⟩) ▸ h'
      · exact (List.mem_cons.1 (List.perm_middle.mem_iff.1 (hm t))).resolve_left
          fun h' => e (congrArg Subtype.val h')
    rw [ht, List.mem_map]
    exact ⟨fun ⟨s, _, hs⟩ e => ha (e ▸ hs ▸ s.2), fun e =>
      ⟨⟨t.1, (Finset.mem_insert.1 t.2).resolve_left e⟩, (increasing T).2.2 _, rfl⟩⟩
  have hc : ((increasing T).cons ha).1 = ⟨a, Finset.mem_insert_self a T⟩ :: l₁ ++ l₂ :=
    congrArg (List.cons _) hT
  have hl : l₁.length = (T.filter (· < a)).card := by
    rw [← List.toFinset_card_of_nodup (List.nodup_append.1 hn).1,
      ← Finset.card_map (Function.Embedding.subtype _)]
    congr 1
    ext i
    simp only [Finset.mem_map, List.mem_toFinset, Finset.mem_filter,
      Function.Embedding.subtype_apply]
    constructor
    · rintro ⟨t, ht, rfl⟩
      have h' : t.1 < a := hs.2.2 t ht _ List.mem_cons_self
      exact ⟨(Finset.mem_insert.1 t.2).resolve_left h'.ne, h'⟩
    · rintro ⟨hi, hia⟩
      refine ⟨⟨i, Finset.mem_insert_of_mem hi⟩,
        (List.mem_append.1 (hm _)).resolve_right fun h' => ?_, rfl⟩
      rcases List.mem_cons.1 h' with h' | h'
      · exact hia.ne (congrArg Subtype.val h')
      · exact hia.not_gt (hs.2.1.1 _ h')
  have hna : (⟨a, Finset.mem_insert_self a T⟩ :: l₁).Nodup :=
    hn'.sublist ((List.sublist_append_left l₁ l₂).cons_cons _)
  have hfix : l₂.map (⟨a, Finset.mem_insert_self a T⟩ :: l₁).formPerm = l₂ :=
    (List.map_congr_left fun t ht => List.formPerm_apply_of_notMem fun h' =>
      (List.disjoint_of_nodup_append (l₁ := _ :: l₁) hn') h' ht).trans (List.map_id _)
  rw [OrientationGroup.mk_eq_zsmul _ (increasing (insert a T))
    (⟨a, Finset.mem_insert_self a T⟩ :: l₁).formPerm ?_, sign_formPerm hna (List.cons_ne_nil _ _)]
  · simp [hl]
  · rw [hc, List.map_append, map_formPerm_eq_rotate hna, hfix, h]
    simp

omit [LinearOrder I] in
/-- The class of an ordering is a basis of the orientation group. -/
theorem exists_coordinate [DecidableEq I] {T : Finset I} (x : SetOrdering T) :
    ∃ ε : OrientationGroup T →+ ℤ,
      ε (OrientationGroup.mk x) = 1 ∧ ∀ ξ, ε ξ • OrientationGroup.mk x = ξ := by
  let ε : OrientationGroup T →+ ℤ :=
    QuotientAddGroup.lift _ (FreeAbelianGroup.lift fun y => ((relSign x y : ℤˣ) : ℤ)) (by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨y, z, σ, hz, rfl⟩
      simp [AddMonoidHom.mem_ker, relSign_mul x y z σ hz, ← mul_assoc, ← Units.val_mul])
  have hε : ∀ y, ε (OrientationGroup.mk y) = ((relSign x y : ℤˣ) : ℤ) := fun y => by
    simp [ε, OrientationGroup.mk]
  refine ⟨ε, by simp [hε, relSign_eq x x 1], fun ξ => ?_⟩
  suffices h : (AddMonoidHom.mk' (fun ξ => ε ξ • OrientationGroup.mk x) fun ξ η => by
      rw [map_add, add_smul]) = AddMonoidHom.id _ from DFunLike.congr_fun h ξ
  refine QuotientAddGroup.addMonoidHom_ext _ (FreeAbelianGroup.lift_ext _ _ fun y => ?_)
  obtain ⟨σ, hσ, -⟩ := existsUnique_perm_map_eq x y
  show ε (OrientationGroup.mk y) • OrientationGroup.mk x = OrientationGroup.mk y
  rw [hε, relSign_eq x y σ hσ, OrientationGroup.mk_eq_zsmul x y σ hσ, smul_smul, ← Units.val_mul,
    Int.units_mul_self, Units.val_one, one_smul]

end Ordering

section Tensor

open Limits

variable {I : Type u} {C : Type*} [Category C] [Preadditive C]

/-- The object `W` with the maps `u` is the tensor product of the object `V` with the abelian group
`E`: every additive family of maps from `V`, indexed by `E`, factors through `u` in one way. -/
def IsTensor {E : Type*} [AddCommGroup E] {V W : C} (u : E →+ (V ⟶ W)) : Prop :=
  ∀ ⦃Z : C⦄ (g : E →+ (V ⟶ Z)), ∃! f : W ⟶ Z, ∀ ξ, u ξ ≫ f = g ξ

/-- The skew cube `W` with the maps `u` is the tensor product of the cube with objects `V` and
edges `φ` with the orientation cube. -/
def IsTensorCube [DecidableEq I] {V : Finset I → C} (φ : ∀ T a, a ∉ T → (V T ⟶ V (insert a T)))
    (W : SkewCube I C) (u : ∀ T, OrientationGroup T →+ (V T ⟶ W.obj T)) : Prop :=
  (∀ T, IsTensor (u T)) ∧ ∀ T a ha ξ,
    u T ξ ≫ W.map T a ha = φ T a ha ≫ u (insert a T) (orientationMap T a ha ξ)

/-- Two tensor products of a cube with the orientation cube have isomorphic complexes. -/
theorem IsTensorCube.nonempty_iso [DecidableEq I] [Fintype I] [HasFiniteBiproducts C]
    {V : Finset I → C} {φ : ∀ T a, a ∉ T → (V T ⟶ V (insert a T))} {W W' : SkewCube I C}
    {u : ∀ T, OrientationGroup T →+ (V T ⟶ W.obj T)}
    {u' : ∀ T, OrientationGroup T →+ (V T ⟶ W'.obj T)} (h : IsTensorCube φ W u)
    (h' : IsTensorCube φ W' u') : Nonempty (W.totalComplex ≅ W'.totalComplex) := by
  have hom_ext : ∀ {W : SkewCube I C} {u : ∀ T, OrientationGroup T →+ (V T ⟶ W.obj T)},
      IsTensorCube φ W u → ∀ {T} {Z : C} {f g : W.obj T ⟶ Z},
      (∀ ξ, u T ξ ≫ f = u T ξ ≫ g) → f = g := fun {W u} h {T Z f g} hfg =>
    (h.1 T (AddMonoidHom.mk' (fun ξ => u T ξ ≫ g) fun ξ η => by
      rw [map_add, Preadditive.add_comp])).unique hfg fun _ => rfl
  choose f hf _ using fun T => h.1 T (u' T)
  choose f' hf' _ using fun T => h'.1 T (u T)
  let i : ∀ T, W.obj T ≅ W'.obj T := fun T =>
    ⟨f T, f' T, hom_ext h fun ξ => by simp [reassoc_of% hf, hf'],
      hom_ext h' fun ξ => by simp [reassoc_of% hf', hf]⟩
  have hi : ∀ T a ha, W.map T a ha ≫ f (insert a T) = f T ≫ W'.map T a ha := fun T a ha =>
    hom_ext h fun ξ => by
      rw [← Category.assoc, h.2, Category.assoc, hf, ← Category.assoc, hf, h'.2]
  refine ⟨HomologicalComplex.Hom.isoOfComponents (fun k => biproduct.mapIso fun L => i L.1) ?_⟩
  rintro k _ rfl
  refine biproduct.hom_ext' _ _ fun L => ?_
  simp [SkewCube.totalComplex, i, Preadditive.comp_sum, Preadditive.sum_comp, reassoc_of% hi]

/-- A cube whose edges have the signs of the increasing orderings is the tensor product with the
orientation cube. -/
theorem exists_isTensorCube_of_sign [LinearOrder I] {V : Finset I → C}
    {φ : ∀ T a, a ∉ T → (V T ⟶ V (insert a T))} {W : SkewCube I C} (i : ∀ T, V T ≅ W.obj T)
    (hi : ∀ T a ha, (i T).hom ≫ W.map T a ha =
      (-1 : ℤ) ^ (T.filter (· < a)).card • φ T a ha ≫ (i (insert a T)).hom) :
    ∃ u, IsTensorCube φ W u := by
  choose ε h1 h2 using fun T : Finset I => exists_coordinate (increasing T)
  refine ⟨fun T => AddMonoidHom.mk' (fun ξ => ε T ξ • (i T).hom) fun ξ η => by
    rw [map_add, add_smul], fun T Z g => ?_, fun T a ha ξ => ?_⟩
  · refine ⟨(i T).inv ≫ g (OrientationGroup.mk (increasing T)), fun ξ => ?_, fun f hf => ?_⟩
    · conv_rhs => rw [← h2 T ξ, map_zsmul]
      simp
    · rw [← hf]
      simp [h1]
  · have h3 : ε (insert a T) (orientationMap T a ha ξ) =
        (-1 : ℤ) ^ (T.filter (· < a)).card * ε T ξ := by
      conv_lhs => rw [← h2 T ξ, map_zsmul, orientationMap_mk, mk_cons_increasing]
      simp [h1, mul_comm]
    simp [h3, hi, mul_smul, smul_comm (ε T ξ)]

end Tensor

variable {m n : ℕ} (D : PD (2 * n) (2 * m))

/-- **The cube of a tangle diagram is `V_D ⊗ E_I`**, where `V_D` has the bimodules of the
resolutions as objects and the saddles as edges. -/
theorem exists_isTensorCube (e : ℤ) :
    ∃ u, IsTensorCube (fun _ a ha => cubeEdge D e a ha rfl) (tangleCube D e) u :=
  exists_isTensorCube_of_sign (fun _ => Iso.refl _) fun T a ha =>
    (Category.id_comp _).trans
      (congrArg (cubeSign D T a • ·) (Category.comp_id (cubeEdge D e a ha rfl)).symm)

/-- **The complex of a tangle diagram is `C(V_D ⊗ E_I)[x]{2 x - y}`**, whichever tensor product is
taken; the shift by `{2 x - y}` is that of the objects of the cube. -/
theorem nonempty_tangleComplex_iso (o : D.Orientation)
    {W : SkewCube D.Crossing (GradedBimodule (ArcAlgebra.grading m) (ArcAlgebra.grading n) ℤ)} {u}
    (h : IsTensorCube (fun _ a ha => cubeEdge D (2 * D.xCount o - D.yCount o) a ha rfl) W u) :
    Nonempty (tangleComplex D o ≅
      (shiftFunctor (CochainComplex _ ℤ) (D.xCount o : ℤ)).obj W.totalComplex) := by
  obtain ⟨_, h'⟩ := exists_isTensorCube D (2 * D.xCount o - D.yCount o)
  exact (h'.nonempty_iso h).map (shiftFunctor _ _).mapIso

end Checks.KhovanovTangleCube
