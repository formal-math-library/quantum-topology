import Canon.Lemmas.DerivedGeometry.ClassifyingStack.ComplexBridge.Sum
import Mathlib.CategoryTheory.FiberedCategory.Fiber

/-!
# Complexes of comodules are cochain complexes of comodules

The fibre over the set with one point of the operator category of complexes of comodules is
equivalent to the category of cochain complexes of comodules, by the cochain complex of pieces.

## Main definitions and results

* `DerivedGeometry.ComoduleTuple.Point k H`: the fibre;
* `DerivedGeometry.ComoduleTuple.toCochainFunctor k H`: the functor, an equivalence.
-/

universe u

open CategoryTheory InfinityCat DerivedGeometry.Koszul

noncomputable section

namespace DerivedGeometry.ComoduleTuple

open ComoduleComplex

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]

variable (k H) in
/-- The fibre of the operator category over the set with one point. -/
abbrev Point : Type (u + 1) :=
  Functor.Fiber (toFinPtd k H) (FinPtd.of 1)

/-- A complex of comodules, as an object of the fibre over the point. -/
abbrev point (M : ComoduleComplex k H) : Point k H :=
  ⟨single M, rfl⟩

/-- An object over the point has one position. -/
theorem card_eq_one (X : Point k H) : X.1.index.card = 1 :=
  congrArg (fun m : FinPtd.{u + 1} => m.card) X.2

/-- The position of an object over the point. -/
def pos (X : Point k H) : Fin X.1.index.card :=
  ⟨0, (card_eq_one X).symm ▸ Nat.one_pos⟩

/-- An object over the point has no other position. -/
theorem eq_pos (X : Point k H) (a : Fin X.1.index.card) : a = pos X :=
  Fin.ext (show a.1 = 0 by have := a.2; have := card_eq_one X; omega)

/-- Every object over the point is a complex. -/
theorem exists_eq_point (X : Point k H) : ∃ M, X = point M := by
  obtain ⟨⟨⟨c⟩, obj⟩, hc⟩ := X
  obtain rfl : c = 1 := congrArg (fun m : FinPtd.{u + 1} => m.card) hc
  exact ⟨obj 0, Subtype.ext (congrArg (ComoduleTuple.mk _)
    (funext fun a => congrArg obj (Subsingleton.elim a 0)))⟩

/-- The complex of an object over the point. -/
abbrev complexOf (X : Point k H) : ComoduleComplex k H :=
  X.1.obj (pos X)

/-- A map over the point keeps the position. -/
theorem indexHom_pos {X Y : Point k H} (φ : X ⟶ Y) (a : Fin X.1.index.card) :
    φ.1.1.indexHom a = some (pos Y) := by
  obtain ⟨M, rfl⟩ := exists_eq_point X
  obtain ⟨N, rfl⟩ := exists_eq_point Y
  have := φ.2
  have h := IsHomLift.fac' (toFinPtd k H) (𝟙 (FinPtd.of 1)) φ.1
  refine (congrFun h a).trans ?_
  simp only [Category.id_comp, eqToHom_trans]
  exact congrArg some (Subsingleton.elim (α := Fin 1) a (pos (point N)))

/-- The inputs at the position of a map over the point. -/
theorem fibre_pos {X Y : Point k H} (φ : X ⟶ Y) :
    fibre φ.1.1.indexHom (pos Y) = {pos X} := by
  ext a
  rw [mem_fibre, Finset.mem_singleton, eq_pos X a]
  exact iff_of_true (indexHom_pos φ (pos X)) rfl

/-- The component of degree `n` of a map over the point. -/
def mapComponent {X Y : Point k H} (φ : X ⟶ Y) (n : ℤ) :
    (complexOf X).deg n →ₗ[k] (complexOf Y).deg n :=
  component (φ.1.1.maps (pos Y)) (fibre_pos φ) n

/-- The components of the identity. -/
theorem mapComponent_id (X : Point k H) (n : ℤ) (u : (complexOf X).deg n) :
    (mapComponent (𝟙 X) n u).1 = u.1 := by
  change (DGModule.slot (fun b => (X.1.obj b).toDGModule.zeroHomog) (pos X)
    (⟨n, u.1, u.2⟩ : (complexOf X).toDGModule.Homog) (pos X)).val = u.1
  exact congrArg DGModule.Homog.val (Function.update_self (β := fun b => (X.1.obj b).toDGModule.Homog)
    (pos X) _ _)

/-- The components of a composite. -/
theorem mapComponent_comp {X Y Z : Point k H} (φ : X ⟶ Y) (ψ : Y ⟶ Z) (n : ℤ)
    (u : (complexOf X).deg n) :
    mapComponent (φ ≫ ψ) n u = mapComponent ψ n (mapComponent φ n u) := by
  refine Subtype.ext ?_
  let x := DGModule.slot (fun b => (X.1.obj b).toDGModule.zeroHomog) (pos X)
    (⟨n, u.1, u.2⟩ : (complexOf X).toDGModule.Homog)
  change (((crossing φ.1.1.indexHom _ fun a => (x a).degree).negOnePow : ℤ)) •
    (ψ.1.1.maps (pos Z)).toFun (MultilinearMap.values φ.1.1.maps x) = _
  rw [crossing_eq_zero, Int.negOnePow_zero, Units.val_one, one_smul]
  · refine (ψ.1.1.maps (pos Z)).congr' fun b hb => ?_
    obtain rfl := eq_pos Y b
    rw [DGModule.slot, Function.update_self]
    refine DGModule.Homog.ext ?_ rfl
    change ∑ a ∈ fibre φ.1.1.indexHom (pos Y), (x a).degree = n
    rw [fibre_pos, Finset.sum_singleton]
    exact congrArg DGModule.Homog.degree
      (Function.update_self (β := fun b => (X.1.obj b).toDGModule.Homog) (pos X) _ _)
  · rintro a ha b hb ⟨hab, -⟩
    exact absurd hab (by rw [eq_pos X a, eq_pos X b]; exact lt_irrefl _)

/-- A map over the point as a map of cochain complexes. -/
def cochainMap {X Y : Point k H} (φ : X ⟶ Y) :
    (complexOf X).toCochain ⟶ (complexOf Y).toCochain where
  f i := pieceHom (mapComponent φ (-i))
    fun u => coact_component (f := φ.1.1.maps (pos Y)) (fibre_pos φ) (φ.1.2 (pos Y)) (-i) u
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    refine Comod.hom_ext (LinearMap.ext fun u => Subtype.ext ?_)
    refine ((complexOf Y).toCochainVal_d i _).trans ?_
    refine (diff_component (φ.1.1.maps (pos Y)) (fibre_pos φ) (-i) (-(i + 1)) (by omega) u).trans ?_
    exact congrArg (fun v => (mapComponent φ (-(i + 1)) v).1)
      (Subtype.ext ((complexOf X).toCochainVal_d i u).symm)

/-- The value of the map of cochain complexes. -/
theorem cochainMap_f {X Y : Point k H} (φ : X ⟶ Y) (i : ℤ) :
    Comod.Hom.toLinearMap ((cochainMap φ).f i) = mapComponent φ (-i) :=
  rfl

variable (k H) in
/-- The cochain complex of pieces, as a functor. -/
def toCochainFunctor : Point k H ⥤ CochainComplex (Comod.{u, u, u} k H) ℤ where
  obj X := (complexOf X).toCochain
  map φ := cochainMap φ
  map_id X := HomologicalComplex.hom_ext _ _ fun i =>
    Comod.hom_ext (LinearMap.ext fun u => Subtype.ext (mapComponent_id X (-i) u))
  map_comp φ ψ := HomologicalComplex.hom_ext _ _ fun i =>
    Comod.hom_ext (LinearMap.ext fun u => mapComponent_comp φ ψ (-i) u)

/-- Maps of algebras from the ground algebra to itself are equal. -/
theorem groundAlgebra_hom_eq (f g : groundAlgebra k ⟶ groundAlgebra k) : f = g :=
  InducedCategory.hom_ext (DGAlgCat.Hom.ext (Subsingleton.elim (α := k →ₐ[k] k) _ _))

instance : (toCochainFunctor k H).Faithful where
  map_injective {X Y φ ψ} h := by
    have hc : ∀ (n : ℤ) (u : (complexOf X).deg n),
        (mapComponent φ n u).1 = (mapComponent ψ n u).1 := fun n => by
      obtain ⟨i, rfl⟩ : ∃ i, n = -i := ⟨-n, (neg_neg n).symm⟩
      intro u
      exact congrArg (fun f : (complexOf X).toCochain ⟶ (complexOf Y).toCochain =>
        (complexOf Y).toCochainVal i (Comod.Hom.toLinearMap (f.f i) u)) h
    refine Subtype.ext (Subtype.ext (ModuleTuple.Hom.ext (groundAlgebra_hom_eq _ _)
      (funext fun a => (indexHom_pos φ a).trans (indexHom_pos ψ a).symm) fun j x => ?_))
    obtain rfl := eq_pos Y j
    exact (toFun_eq_component (φ.1.1.maps (pos Y)) (fibre_pos φ) x).trans
      ((hc _ ⟨(x (pos X)).val, (x (pos X)).mem⟩).trans
        (toFun_eq_component (ψ.1.1.maps (pos Y)) (fibre_pos ψ) x).symm)

/-- A value of a map of cochain complexes of pieces only depends on the degree. -/
theorem cochainVal_congr {M N : ComoduleComplex k H} (h : M.toCochain ⟶ N.toCochain) {i i' : ℤ}
    (e : i = i') (v : M.toComod.carrier) (hv : v ∈ M.deg (-i)) (hv' : v ∈ M.deg (-i')) :
    N.toCochainVal i (Comod.Hom.toLinearMap (h.f i) ⟨v, hv⟩) =
      N.toCochainVal i' (Comod.Hom.toLinearMap (h.f i') ⟨v, hv'⟩) := by
  subst e
  rfl

instance : (toCochainFunctor k H).Full where
  map_surjective {X Y} h := by
    obtain ⟨M, rfl⟩ := exists_eq_point X
    obtain ⟨N, rfl⟩ := exists_eq_point Y
    change M.toCochain ⟶ N.toCochain at h
    let g : ∀ n, M.deg n →ₗ[k] N.deg n := fun n =>
      ((N.deg (- -n)).subtype ∘ₗ Comod.Hom.toLinearMap (h.f (-n)) ∘ₗ
        (LinearEquiv.ofEq _ _ (congrArg M.deg (neg_neg n).symm)).toLinearMap).codRestrict (N.deg n)
          fun u => (congrArg N.deg (neg_neg n)).le (Subtype.prop _)
    have hg : ∀ n i (e : -n = i) (u : M.deg n) (hu : u.1 ∈ M.deg (-i)),
        (g n u).1 = N.toCochainVal i (Comod.Hom.toLinearMap (h.f i) ⟨u.1, hu⟩) :=
      fun n i e u hu => cochainVal_congr h e u.1 _ hu
    have hd : ∀ n (u : M.deg n),
        N.diff (g n u).1 = (g (n - 1) ⟨M.diff u.1, M.d_mem u.2⟩).1 := fun n u => by
      have hu : u.1 ∈ M.deg (- -n) := (congrArg M.deg (neg_neg n)).ge u.2
      let v : (M.toCochain.X (-n)).carrier := ⟨u.1, hu⟩
      rw [hg n (-n) rfl u hu, ← N.toCochainVal_d]
      have hcomm : Comod.Hom.toLinearMap (N.toCochain.d (-n) (-n + 1))
            (Comod.Hom.toLinearMap (h.f (-n)) v) =
          Comod.Hom.toLinearMap (h.f (-n + 1))
            (Comod.Hom.toLinearMap (M.toCochain.d (-n) (-n + 1)) v) :=
        LinearMap.congr_fun (congrArg Comod.Hom.toLinearMap (h.comm (-n) (-n + 1))) v
      refine (congrArg (N.toCochainVal (-n + 1)) hcomm).trans ?_
      refine Eq.trans ?_ (hg (n - 1) (-n + 1) (by omega) _
        ((congrArg M.deg (by omega : -(-n + 1) = n - 1)).ge (M.d_mem u.2))).symm
      exact congrArg (fun w => N.toCochainVal (-n + 1) (Comod.Hom.toLinearMap (h.f (-n + 1)) w))
        (Subtype.ext (M.toCochainVal_d (-n) v))
    have hS : fibre (fun _ => some (0 : Fin 1) : FinPtd.of.{u} 1 ⟶ FinPtd.of 1) (0 : Fin 1) =
        {(0 : Fin 1)} := by
      ext a
      simp [Subsingleton.elim a (0 : Fin 1)]
    let F : MultilinearMap (𝟙 (groundAlgebra k).obj) (fun _ : Fin 1 => M.toDGModule)
        (fibre (fun _ => some (0 : Fin 1) : FinPtd.of.{u} 1 ⟶ FinPtd.of 1) (0 : Fin 1))
        N.toDGModule :=
      ofComponents (M := fun _ : Fin 1 => M) (a := (0 : Fin 1)) _ hS g hd
    have hgi : ∀ (n : ℤ) (u : M.deg n), N.toComod.coact (g n u).1 =
        ((N.deg n).subtype ∘ₗ g n).rTensor H ((M.piece n).coact u) := fun n => by
      obtain ⟨i, rfl⟩ : ∃ i, n = -i := ⟨-n, (neg_neg n).symm⟩
      intro u
      have hgv : g (-i) = Comod.Hom.toLinearMap (h.f i) :=
        LinearMap.ext fun v => Subtype.ext (hg (-i) i (neg_neg i) v v.2)
      rw [hgv]
      exact coact_hom_apply (h.f i) u
    have hF : IsEquivariant (M := fun _ : Fin 1 => M) F :=
      isEquivariant_of_component (M := fun _ : Fin 1 => M) F hS fun n u => by
        rw [component_ofComponents]
        exact hgi n u
    let f : single M ⟶ single N :=
      ⟨{ algHom := 𝟙 (groundAlgebra k)
         indexHom := fun _ => some (0 : Fin 1)
         maps := fun j => (Subsingleton.elim (α := Fin 1) 0 j) ▸ F },
        fun j => by
          obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) j 0
          exact hF⟩
    have hf : (toFinPtd k H).IsHomLift (𝟙 (FinPtd.of 1)) f :=
      IsHomLift.of_fac' _ _ _ rfl rfl (by
        simp only [Category.id_comp]
        exact funext fun a => congrArg some (Subsingleton.elim (α := Fin 1) _ _))
    refine ⟨⟨f, hf⟩, HomologicalComplex.hom_ext _ _ fun i => Comod.hom_ext ?_⟩
    refine LinearMap.ext fun u => Subtype.ext ?_
    refine (congrArg Subtype.val (LinearMap.congr_fun
      (component_ofComponents (M := fun _ : Fin 1 => M) (a := (0 : Fin 1)) _ hS g hd (-i)) u)).trans ?_
    exact hg (-i) i (neg_neg i) u u.2

instance : (toCochainFunctor k H).EssSurj where
  mem_essImage K := ⟨point (ofCochain K), ⟨(toCochainIso K).symm⟩⟩

instance : (toCochainFunctor k H).IsEquivalence where

end DerivedGeometry.ComoduleTuple
