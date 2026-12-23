import Canon.Lemmas.DerivedGeometry.SmoothDescent.HeartIndexedModules
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Endomorphism

/-!
# The points and forms of the values of systems of modules

Let additive functors from the modules over the values of a diagram of rings be compatible with a
functor on all indexed modules.  Then an element of a module of a system gives a map from the
value of the rings to that of the system and a form gives a map back, the elements forming
squares along the arrows of the index, and a transition map that is a sum of products of forms
and elements gives the sum of the composites.

## Main definitions and results

* `DerivedGeometry.IndexedModule.ofModuleAt`: the modules over one value.
* `DerivedGeometry.SupportConditions.unitScalar`: the scalars on the value of the rings.
* `DerivedGeometry.SupportConditions.exists_points_forms`: the points and the forms.
-/

universe u v v' w w'

open CategoryTheory

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {J : Type (u + 1)} [SmallCategory J]
  {r : J ⥤ CommAlgCat.{u} k}

namespace IndexedModule

/-- The modules over the value at an index, as indexed modules. -/
def ofModuleAt (j : J) : ModuleCat.{u} (r.obj j) ⥤ IndexedModule r where
  obj M := ⟨j, ⟨r.obj j, M⟩, Iso.refl _⟩
  map f := ⟨𝟙 j, ⟨𝟙 _, f.hom.toAddMonoidHom, fun c m => f.hom.map_smul c m⟩, by
    change r.map (𝟙 j) ≫ 𝟙 (r.obj j) = 𝟙 (r.obj j) ≫ 𝟙 (r.obj j)
    rw [r.map_id]⟩
  map_id _ := hom_ext rfl fun _ => rfl
  map_comp _ _ := hom_ext (Category.comp_id (𝟙 j)).symm fun _ => rfl

/-- The map of the values of the rings along an arrow, as a map of indexed modules. -/
def ringMap {i j : J} (θ : i ⟶ j) :
    (ofModuleAt i).obj (ModuleCat.of (r.obj i) (r.obj i)) ⟶
      (ofModuleAt j).obj (ModuleCat.of (r.obj j) (r.obj j)) :=
  ⟨θ, ⟨r.map θ, (r.map θ).hom.toRingHom.toAddMonoidHom,
    fun c m => (r.map θ).hom.toRingHom.map_mul c m⟩,
    (Category.comp_id _).trans (Category.id_comp _).symm⟩

end IndexedModule

namespace SupportConditions

open IndexedModule

/-- An element of a module, as a map from the ring. -/
abbrev pointHom {j : J} {M : ModuleCat.{u} (r.obj j)} (m : M) :
    ModuleCat.of (r.obj j) (r.obj j) ⟶ M :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton (r.obj j) M m)

/-- Elements go along the transition maps of a system. -/
theorem map_pointHom_comp_sectionFunctor (W : BaseChangeSystem r) {i j : J} (θ : i ⟶ j)
    (m : W.obj i) :
    (ofModuleAt i).map (pointHom m) ≫ W.sectionFunctor.map θ =
      ringMap θ ≫ (ofModuleAt j).map (pointHom (W.map θ m)) :=
  IndexedModule.hom_ext ((Category.id_comp θ).trans (Category.comp_id θ).symm) fun c =>
    (W.map θ).map_smulₛₗ c m

/-- Multiplications go along the maps of rings. -/
theorem map_pointHom_comp_ringMap {i j : J} (θ : i ⟶ j) (c : r.obj i) :
    (ofModuleAt i).map (pointHom (M := ModuleCat.of (r.obj i) (r.obj i)) c) ≫ ringMap θ =
      ringMap θ ≫ (ofModuleAt j).map
        (pointHom (M := ModuleCat.of (r.obj j) (r.obj j)) ((r.map θ).hom c)) :=
  IndexedModule.hom_ext ((Category.id_comp θ).trans (Category.comp_id θ).symm) fun d =>
    (r.map θ).hom.map_mul (d : r.obj i) c

variable {B : Type*} [Category B] {ρ : B ⥤ J} {E : B → Type w} [∀ b, Category.{v} (E b)]
  {X : Type w'} [Category.{v'} X] {κ : ∀ b, E b ⥤ X}
  {T : ∀ b, ModuleCat.{u} (r.obj (ρ.obj b)) ⥤ E b} {Γ : IndexedModule r ⥤ X}
  (g : ∀ b, T b ⋙ κ b ≅ ofModuleAt (ρ.obj b) ⋙ Γ)

/-- A square of indexed modules gives one of the values. -/
theorem map_square {i j : B} {A C : ModuleCat.{u} (r.obj (ρ.obj i))}
    {A' C' : ModuleCat.{u} (r.obj (ρ.obj j))} {f : A ⟶ C} {f' : A' ⟶ C'}
    {α : (ofModuleAt (ρ.obj i)).obj A ⟶ (ofModuleAt (ρ.obj j)).obj A'}
    {β : (ofModuleAt (ρ.obj i)).obj C ⟶ (ofModuleAt (ρ.obj j)).obj C'}
    (h : (ofModuleAt (ρ.obj i)).map f ≫ β = α ≫ (ofModuleAt (ρ.obj j)).map f')
    {P Q : E i} {P' Q' : E j} (p : P ≅ (T i).obj A) (q : Q ≅ (T i).obj C)
    (p' : P' ≅ (T j).obj A') (q' : Q' ≅ (T j).obj C')
    {a : (κ i).obj P ⟶ (κ j).obj P'} {b : (κ i).obj Q ⟶ (κ j).obj Q'}
    (ha : a ≫ (κ j).map p'.hom ≫ (g j).hom.app A' =
      (κ i).map p.hom ≫ (g i).hom.app A ≫ Γ.map α)
    (hb : b ≫ (κ j).map q'.hom ≫ (g j).hom.app C' =
      (κ i).map q.hom ≫ (g i).hom.app C ≫ Γ.map β) :
    (κ i).map (p.hom ≫ (T i).map f ≫ q.inv) ≫ b =
      a ≫ (κ j).map (p'.hom ≫ (T j).map f' ≫ q'.inv) := by
  have n : ∀ (l : B) {M N : ModuleCat.{u} (r.obj (ρ.obj l))} (m : M ⟶ N),
      (κ l).map ((T l).map m) ≫ (g l).hom.app N =
        (g l).hom.app M ≫ Γ.map ((ofModuleAt (ρ.obj l)).map m) :=
    fun l M N m => (g l).hom.naturality m
  rw [← cancel_mono ((κ j).map q'.hom ≫ (g j).hom.app C')]
  simp only [Category.assoc, Functor.map_comp]
  rw [hb]
  rw [← Functor.map_comp_assoc _ q'.inv, q'.inv_hom_id, CategoryTheory.Functor.map_id,
    Category.id_comp, n, ← Functor.map_comp_assoc _ q.inv, q.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp, reassoc_of% (n i f), ← Γ.map_comp, h,
    Γ.map_comp, reassoc_of% ha]

variable [∀ j, Preadditive (E j)] [∀ j, (T j).Additive] {O : ∀ j, E j}
  (e : ∀ j, O j ≅ (T j).obj (ModuleCat.of (r.obj (ρ.obj j)) (r.obj (ρ.obj j))))

/-- The scalars of the value of the rings. -/
def unitScalar (j : B) : r.obj (ρ.obj j) →+* End (O j) where
  toFun c := (e j).hom ≫ (T j).map (pointHom c) ≫ (e j).inv
  map_one' := by
    rw [show pointHom (M := ModuleCat.of (r.obj (ρ.obj j)) (r.obj (ρ.obj j))) 1 = 𝟙 _ from
      ModuleCat.hom_ext (LinearMap.ext fun c => mul_one c), CategoryTheory.Functor.map_id,
      Category.id_comp, Iso.hom_inv_id]
    rfl
  map_mul' c d := by
    rw [End.mul_def, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
      ← Functor.map_comp_assoc]
    exact congrArg (fun m => (e j).hom ≫ (T j).map m ≫ (e j).inv)
      (ModuleCat.hom_ext (LinearMap.ext fun x =>
        (show x * (c * d) = (x * d) * c by rw [mul_comm c d, mul_assoc])))
  map_zero' := by
    rw [show pointHom (M := ModuleCat.of (r.obj (ρ.obj j)) (r.obj (ρ.obj j))) 0 = 0 from
      ModuleCat.hom_ext (LinearMap.ext fun c => mul_zero c), Functor.map_zero, Limits.zero_comp,
      Limits.comp_zero]
  map_add' c d := by
    rw [show pointHom (M := ModuleCat.of (r.obj (ρ.obj j)) (r.obj (ρ.obj j))) (c + d) =
        pointHom (M := ModuleCat.of (r.obj (ρ.obj j)) (r.obj (ρ.obj j))) c + pointHom d from
      ModuleCat.hom_ext (LinearMap.ext fun x => mul_add x c d), Functor.map_add,
      Preadditive.add_comp, Preadditive.comp_add]

variable {oA : ∀ {i j : B}, (i ⟶ j) → ((κ i).obj (O i) ⟶ (κ j).obj (O j))}
  (he : ∀ {i j : B} (θ : i ⟶ j), oA θ ≫ (κ j).map (e j).hom ≫ (g j).hom.app _ =
    (κ i).map (e i).hom ≫ (g i).hom.app _ ≫ Γ.map (ringMap (ρ.map θ)))

include he in
/-- The scalars form squares along the arrows. -/
theorem map_unitScalar_comp {i j : B} (θ : i ⟶ j) (c : r.obj (ρ.obj i)) :
    (κ i).map (unitScalar e i c) ≫ oA θ =
      oA θ ≫ (κ j).map (unitScalar e j ((r.map (ρ.map θ)).hom c)) :=
  map_square g (map_pointHom_comp_ringMap (ρ.map θ) c) (e i) (e i) (e j) (e j) (he θ) (he θ)

variable {ι : Type*} [Category ι] (V : ι ⥤ BaseChangeSystem r) {M : ι → ∀ j, E j}
  (mA : ∀ a {i j : B}, (i ⟶ j) → ((κ i).obj (M a i) ⟶ (κ j).obj (M a j)))
  (mM : ∀ {a b : ι}, (a ⟶ b) → ∀ j, M a j ⟶ M b j)
  (q : ∀ a j, M a j ≅ (T j).obj ((V.obj a).obj (ρ.obj j)))
  (hq : ∀ a {i j : B} (θ : i ⟶ j), mA a θ ≫ (κ j).map (q a j).hom ≫ (g j).hom.app _ =
    (κ i).map (q a i).hom ≫ (g i).hom.app _ ≫ Γ.map ((V.obj a).sectionFunctor.map (ρ.map θ)))
  (hh : ∀ {a b : ι} (h : a ⟶ b) (j : B), mM h j ≫ (q b j).hom =
    (q a j).hom ≫ (T j).map ((V.map h).app (ρ.obj j)))

include he hq hh in
/-- **The points and the forms of the values of a system.** Elements give maps from the value of
the rings, linearly, naturally and in squares along the arrows; forms give maps back, and sums of
products of forms and elements give sums of composites. -/
theorem exists_points_forms :
    ∃ (u : ∀ a j, (V.obj a).obj (ρ.obj j) →+ (O j ⟶ M a j))
      (φ : ∀ a j, ((V.obj a).obj (ρ.obj j) →ₗ[r.obj (ρ.obj j)] r.obj (ρ.obj j)) →
        (M a j ⟶ O j)),
      (∀ a j c m, u a j (c • m) = unitScalar e j c ≫ u a j m) ∧
      (∀ {a b : ι} (h : a ⟶ b) j m, u a j m ≫ mM h j = u b j (((V.map h).app (ρ.obj j)).hom m)) ∧
      (∀ a {i j : B} (θ : i ⟶ j) m, (κ i).map (u a i m) ≫ mA a θ =
        oA θ ≫ (κ j).map (u a j ((V.obj a).map (ρ.map θ) m))) ∧
      (∀ a j f m, u a j m ≫ φ a j f = unitScalar e j (f m)) ∧
      ∀ {a b : ι} (h : a ⟶ b) (j : B) {n : ℕ}
        (f : Fin n → ((V.obj a).obj (ρ.obj j) →ₗ[r.obj (ρ.obj j)] r.obj (ρ.obj j)))
        (s : Fin n → (V.obj b).obj (ρ.obj j)),
        (∀ m, ((V.map h).app (ρ.obj j)).hom m = ∑ l, f l m • s l) →
          mM h j = ∑ l, φ a j (f l) ≫ u b j (s l) := by
  let u : ∀ a j, (V.obj a).obj (ρ.obj j) →+ (O j ⟶ M a j) := fun a j =>
    AddMonoidHom.mk' (fun m => (e j).hom ≫ (T j).map (pointHom m) ≫ (q a j).inv) fun m m' => by
      rw [show pointHom (m + m') = pointHom m + pointHom m' from
        ModuleCat.hom_ext (LinearMap.ext fun x => smul_add x m m'), Functor.map_add,
        Preadditive.add_comp, Preadditive.comp_add]
  refine ⟨u, fun a j f => (q a j).hom ≫ (T j).map (ModuleCat.ofHom f) ≫ (e j).inv,
    fun a j c m => ?_, fun {a b} h j m => ?_, fun a {i j} θ m => ?_, fun a j f m => ?_,
    fun {a b} h j n f s hs => ?_⟩
  · change _ = ((e j).hom ≫ (T j).map (pointHom c) ≫ (e j).inv) ≫
      (e j).hom ≫ (T j).map (pointHom m) ≫ (q a j).inv
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp_assoc]
    exact congrArg (fun m' => (e j).hom ≫ (T j).map m' ≫ (q a j).inv)
      (ModuleCat.hom_ext (LinearMap.ext fun x => smul_smul x c m))
  · change ((e j).hom ≫ _ ≫ _) ≫ mM h j = (e j).hom ≫ _ ≫ _
    rw [← cancel_mono (q b j).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, hh h j,
      Iso.inv_hom_id_assoc, ← Functor.map_comp]
    exact congrArg (fun m' => (e j).hom ≫ (T j).map m')
      (ModuleCat.hom_ext (LinearMap.ext fun x => ((V.map h).app (ρ.obj j)).hom.map_smul x m))
  · exact map_square g (map_pointHom_comp_sectionFunctor (V.obj a) (ρ.map θ) m) (e i) (q a i) (e j)
      (q a j) (he θ) (hq a θ)
  · change ((e j).hom ≫ _ ≫ _) ≫ (q a j).hom ≫ _ = (e j).hom ≫ _ ≫ _
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp_assoc]
    exact congrArg (fun m' => (e j).hom ≫ (T j).map m' ≫ (e j).inv)
      (ModuleCat.hom_ext (LinearMap.ext fun x => f.map_smul x m))
  · have hT : (V.map h).app (ρ.obj j) = ∑ l, ModuleCat.ofHom (f l) ≫ pointHom (s l) :=
      ModuleCat.hom_ext (LinearMap.ext fun m => by
        rw [hs m, ModuleCat.hom_sum, LinearMap.sum_apply]
        rfl)
    rw [← cancel_mono (q b j).hom, hh h j, hT, Functor.map_sum, Preadditive.comp_sum,
      Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [u, AddMonoidHom.mk'_apply, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Iso.inv_hom_id_assoc, Functor.map_comp]

end SupportConditions

end DerivedGeometry
