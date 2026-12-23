import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.CategoryTheory.EssentiallySmall
import Mathlib.CategoryTheory.Sites.CoverLifting

/-!
# The site of a Čech nerve

Let `Y` be a presheaf of sets on a category `C`. Its Čech nerve is the simplicial presheaf with the
values `Y(c) ^ (n + 1)`. The simplices of the Čech nerve over all objects of `C` form a category.
A topology on `C` gives a topology on it. The sheaves for this topology are the sheaves on the Čech
nerve, as a simplicial object.

## Main definitions

* `CategoryTheory.CechSite Y`: the category of the simplices of the Čech nerve.
* `CategoryTheory.CechSite.proj Y`: the functor to `C`.
* `CategoryTheory.CechSite.topology Y J`: the topology that a topology `J` on `C` gives.
-/

universe w v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- A simplex of the Čech nerve of a presheaf of sets `Y`, over an object of the category. -/
structure CechSite (Y : Cᵒᵖ ⥤ Type w) where
  /-- The dimension of the simplex. -/
  dim : SimplexCategory
  /-- The object over which the simplex lies. -/
  base : C
  /-- The vertices of the simplex. -/
  vertex : Fin (dim.len + 1) → Y.obj (.op base)

namespace CechSite

variable {Y : Cᵒᵖ ⥤ Type w}

/-- A morphism of simplices of the Čech nerve: a map of the dimensions and a map of the objects,
such that the vertices of the target are those of a face of the source. -/
@[ext]
structure Hom (P Q : CechSite Y) where
  /-- The map of the dimensions. -/
  face : Q.dim ⟶ P.dim
  /-- The map of the objects. -/
  base : P.base ⟶ Q.base
  map_vertex (j : Fin (Q.dim.len + 1)) :
    Y.map base.op (Q.vertex j) = P.vertex (face.toOrderHom j)

instance : Category (CechSite Y) where
  Hom := Hom
  id P := ⟨𝟙 _, 𝟙 _, fun j ↦ congr($(Y.map_id _) (P.vertex j))⟩
  comp {_ _ R} f g := ⟨g.face ≫ f.face, f.base ≫ g.base, fun j ↦
    congr($(Y.map_comp g.base.op f.base.op) (R.vertex j)).trans
      ((congrArg (Y.map f.base.op) (g.map_vertex j)).trans (f.map_vertex _))⟩
  id_comp _ := Hom.ext (Category.comp_id _) (Category.id_comp _)
  comp_id _ := Hom.ext (Category.id_comp _) (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _).symm (Category.assoc _ _ _)

variable {P Q R : CechSite Y}

@[ext]
theorem hom_ext {f g : P ⟶ Q} (h : f.face = g.face) (h' : f.base = g.base) : f = g :=
  Hom.ext h h'

@[simp]
theorem face_id : Hom.face (𝟙 P) = 𝟙 P.dim := rfl

@[simp]
theorem base_id : Hom.base (𝟙 P) = 𝟙 P.base := rfl

@[simp]
theorem face_comp (f : P ⟶ Q) (g : Q ⟶ R) : (f ≫ g).face = g.face ≫ f.face := rfl

@[simp]
theorem base_comp (f : P ⟶ Q) (g : Q ⟶ R) : (f ≫ g).base = f.base ≫ g.base := rfl

variable (Y) in
/-- The functor that takes a simplex of the Čech nerve to the object over which it lies. -/
@[simps]
def proj : CechSite Y ⥤ C where
  obj P := P.base
  map f := f.base

variable (P) in
/-- The restriction of a simplex along a morphism. -/
@[simps]
def restrict {c : C} (u : c ⟶ P.base) : CechSite Y :=
  ⟨P.dim, c, fun j ↦ Y.map u.op (P.vertex j)⟩

variable (P) in
/-- The morphism from the restriction of a simplex. -/
@[simps]
def restrictMap {c : C} (u : c ⟶ P.base) : P.restrict u ⟶ P :=
  ⟨𝟙 _, u, fun _ ↦ rfl⟩

variable (P) in
/-- The morphism between restrictions along a composition. -/
@[simps]
def restrictComp {c d : C} (u : c ⟶ P.base) (v : d ⟶ c) : P.restrict (v ≫ u) ⟶ P.restrict u :=
  ⟨𝟙 _, v, fun j ↦ congr($(Y.map_comp u.op v.op) (P.vertex j)).symm⟩

@[reassoc (attr := simp)]
theorem restrictComp_restrictMap {c d : C} (u : c ⟶ P.base) (v : d ⟶ c) :
    P.restrictComp u v ≫ P.restrictMap u = P.restrictMap (v ≫ u) :=
  hom_ext (Category.comp_id _) rfl

/-- The morphism of restrictions that a morphism of simplices gives. -/
@[simps]
def mapRestrict (f : P ⟶ Q) {c : C} (u : c ⟶ P.base) : P.restrict u ⟶ Q.restrict (u ≫ f.base) :=
  ⟨f.face, 𝟙 c, fun j ↦ congr($(Y.map_id _) _).trans
    (congr($(Y.map_comp f.base.op u.op) (Q.vertex j)).trans
      (congrArg (Y.map u.op) (f.map_vertex j)))⟩

@[reassoc (attr := simp)]
theorem mapRestrict_restrictMap (f : P ⟶ Q) {c : C} (u : c ⟶ P.base) :
    mapRestrict f u ≫ Q.restrictMap (u ≫ f.base) = P.restrictMap u ≫ f :=
  hom_ext ((Category.id_comp _).trans (Category.comp_id _).symm) (Category.id_comp _)

instance [LocallySmall.{w} C] : LocallySmall.{w} (CechSite Y) where
  hom_small P Q := small_of_injective (β := (Q.dim ⟶ P.dim) × (P.base ⟶ Q.base))
    (f := fun f ↦ (f.face, f.base)) fun _ _ h ↦ hom_ext congr(($h).1) congr(($h).2)

variable (P) in
/-- The restriction of a simplex along an isomorphism. -/
def restrictIso {c : C} (i : c ≅ P.base) : P.restrict i.hom ≅ P where
  hom := P.restrictMap i.hom
  inv := ⟨𝟙 _, i.inv, fun j ↦ congr($(Y.map_comp i.hom.op i.inv.op) (P.vertex j)).symm.trans (by
    rw [← op_comp, i.inv_hom_id]
    exact congr($(Y.map_id _) (P.vertex j)))⟩
  hom_inv_id := hom_ext (Category.comp_id _) i.hom_inv_id
  inv_hom_id := hom_ext (Category.comp_id _) i.inv_hom_id

instance [EssentiallySmall.{w} C] : EssentiallySmall.{w} (CechSite Y) := by
  let e := equivSmallModel.{w} C
  let f (P : Σ (n : SimplexCategory) (c : SmallModel.{w} C),
      (Fin (n.len + 1) → Y.obj (.op (e.inverse.obj c)))) : Skeleton (CechSite Y) :=
    toSkeleton ⟨P.1, e.inverse.obj P.2.1, P.2.2⟩
  refine (essentiallySmall_iff _).2 ⟨small_of_surjective (f := f) fun P ↦ ?_, inferInstance⟩
  obtain ⟨P, rfl⟩ := Quotient.exists_rep P
  let i := (e.unitIso.app P.base).symm
  exact ⟨⟨P.dim, e.functor.obj P.base, (P.restrict i.hom).vertex⟩,
    congr_toSkeleton_of_iso (P.restrictIso i)⟩

/-- The sieve of the morphisms of `C` along which the restriction lies in a sieve of simplices. -/
def baseSieve (T : Sieve P) : Sieve P.base where
  arrows _ u := T (P.restrictMap u)
  downward_closed {_ _ u} h v := by
    rw [← restrictComp_restrictMap]
    exact T.downward_closed h _

theorem baseSieve_apply {T : Sieve P} {c : C} {u : c ⟶ P.base} :
    baseSieve T u ↔ T (P.restrictMap u) :=
  Iff.rfl

theorem pullback_baseSieve_le (T : Sieve Q) (f : P ⟶ Q) :
    (baseSieve T).pullback f.base ≤ baseSieve (T.pullback f) := fun c u hu ↦ by
  change T (P.restrictMap u ≫ f)
  rw [← mapRestrict_restrictMap]
  exact T.downward_closed hu _

variable (Y) in
/-- The topology on the category of the simplices of the Čech nerve: a sieve is a covering, if the
restrictions in it cover the object over which the simplex lies. -/
def topology (J : GrothendieckTopology C) : GrothendieckTopology (CechSite Y) where
  sieves P := {T | baseSieve T ∈ J P.base}
  top_mem' P := J.superset_covering (fun _ _ _ ↦ trivial) (J.top_mem P.base)
  pullback_stable' P Q T f hT :=
    J.superset_covering (pullback_baseSieve_le T f) (J.pullback_stable f.base hT)
  transitive' P T hT T' hT' := J.transitive hT _ fun c u hu ↦ by
    refine J.superset_covering (fun d v hv ↦ ?_) (hT' hu)
    let f : P.restrict (v ≫ u) ⟶ (P.restrict u).restrict v := ⟨𝟙 _, 𝟙 _, fun j ↦
      congr($(Y.map_id _) _).trans congr($(Y.map_comp u.op v.op) (P.vertex j)).symm⟩
    have hf : f ≫ (P.restrict u).restrictMap v ≫ P.restrictMap u = P.restrictMap (v ≫ u) :=
      hom_ext ((Category.comp_id _).trans (Category.comp_id _)) (Category.id_comp _)
    change T' (P.restrictMap (v ≫ u))
    rw [← hf]
    exact T'.downward_closed hv f

variable {J : GrothendieckTopology C}

theorem mem_topology_iff {T : Sieve P} : T ∈ topology Y J P ↔ baseSieve T ∈ J P.base :=
  Iff.rfl

instance : (proj Y).IsCocontinuous (topology Y J) J where
  cover_lift hT := hT

instance : (proj Y).IsContinuous (topology Y J) J where
  op_comp_isSheaf_of_types G P T hT x hx := by
    have hG : Presieve.IsSheaf J G.obj := (isSheaf_iff_isSheaf_of_type _ _).1 G.property
    have hx' := (Presieve.compatible_iff_sieveCompatible x).1 hx
    have hT' {Q Q' : CechSite Y} {f : Q ⟶ P} {g : Q' ⟶ Q} {h : Q' ⟶ P} (hf : T f)
        (e : g ≫ f = h) : T h := e ▸ T.downward_closed hf g
    have key {Q Q' : CechSite Y} {f : Q ⟶ P} {g : Q' ⟶ Q} {h : Q' ⟶ P} (hf : T f)
        (e : g ≫ f = h) : x h (hT' hf e) = G.obj.map g.base.op (x f hf) := by
      subst e
      exact hx' f g hf
    let y : Presieve.FamilyOfElements G.obj (baseSieve T).arrows := fun c u hu ↦ x _ hu
    have hy : y.Compatible := (Presieve.compatible_iff_sieveCompatible y).2 fun c d u v hu ↦
      key hu (restrictComp_restrictMap u v)
    obtain ⟨t, ht, ht'⟩ := hG _ hT y hy
    refine ⟨t, fun Q f hf ↦ ?_, fun t' h ↦ ht' t' fun c u hu ↦ h _ hu⟩
    refine (hG.isSeparated _ (J.pullback_stable f.base hT)).ext fun d v hv ↦ ?_
    have h₁ : G.obj.map v.op (G.obj.map f.base.op t) = x (P.restrictMap (v ≫ f.base)) hv :=
      congr($(G.obj.map_comp f.base.op v.op) t).symm.trans (ht _ hv)
    have h₂ := key hv (mapRestrict_restrictMap f v)
    exact h₁.trans ((congr($(G.obj.map_id _) _).symm.trans h₂.symm).trans (key hf rfl))

end CechSite

end CategoryTheory
