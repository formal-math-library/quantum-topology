import Canon.InfinityCat.FilteredExtension
import Canon.InfinityCat.IndCompletionPredicate
import Canon.Lemmas.DerivedGeometry.FlatDescent.SemilinearBaseChange
import Canon.Lemmas.InfinityCat.CompactObjects.HomCommutesCompact
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.SmallColimits

/-!
# Base change of maps passes to filtered colimits

Let `Φ` be an additive functor, `x` an object and let rings act on `x` and on `Φ x`, compatibly
along a map of rings.  The rings act on maps out of `x` and out of `Φ x` by precomposition and `Φ`
is semilinear.  The objects `y` at which it exhibits the maps `Φ x → Φ y` as the base change of
the maps `x → y` are closed under isomorphism and under filtered colimits with which maps out of
`x` and out of `Φ x` commute.  For a functor preserving filtered colimits out of an Ind-completion
and compact `x` and image of `x`, it is enough to know this at the generators.

## Main definitions and results

* `CategoryTheory.IsHomBaseChange`: the property of `y`.
* `CategoryTheory.IsHomBaseChange.of_homCommutes`: filtered colimits.
* `InfinityCat.isHomBaseChange_of_isIndCompletion`: extension from the generators.
-/

universe w u

open CategoryTheory CategoryTheory.Triangulated TensorProduct

namespace CategoryTheory

variable {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
  {A B : Type*} [CommRing A] [CommRing B]

/-- Maps out of an object with an action of a commutative ring as a module over it. -/
@[reducible] def homModule {x : C} (α : A →+* End x) (y : C) : Module A (x ⟶ y) where
  smul a f := α a ≫ f
  one_smul f := by
    show α 1 ≫ f = f
    rw [map_one]
    exact Category.id_comp f
  mul_smul a b f := by
    show α (a * b) ≫ f = α a ≫ α b ≫ f
    rw [mul_comm, map_mul, End.mul_def, Category.assoc]
  smul_zero a := Limits.comp_zero
  smul_add a f g := Preadditive.comp_add _ _ _ (α a) f g
  add_smul a b f := by
    show α (a + b) ≫ f = α a ≫ f + α b ≫ f
    rw [map_add]
    exact Preadditive.add_comp _ _ _ (α a) (α b) f
  zero_smul f := by
    show α 0 ≫ f = 0
    rw [map_zero]
    exact Limits.zero_comp

variable (Φ : C ⥤ D) [Φ.Additive] (φ : A →+* B) {x : C} (α : A →+* End x)
  (β : B →+* End (Φ.obj x)) (hαβ : ∀ a, Φ.map (α a) = β (φ a))

/-- A functor on maps out of `x`, as a semilinear map. -/
def homSemilinear (y : C) :
    letI := homModule α y
    letI := homModule β (Φ.obj y)
    (x ⟶ y) →ₛₗ[φ] (Φ.obj x ⟶ Φ.obj y) :=
  letI := homModule α y
  letI := homModule β (Φ.obj y)
  { toFun := fun f => Φ.map f
    map_add' := fun _ _ => Φ.map_add
    map_smul' := fun a f => (Φ.map_comp (α a) f).trans (congrArg (· ≫ Φ.map f) (hαβ a)) }

/-- The maps `Φ x → Φ y` are the base change of the maps `x → y`. -/
def IsHomBaseChange (y : C) : Prop :=
  letI := homModule α y
  letI := homModule β (Φ.obj y)
  (homSemilinear Φ φ α β hαβ y).IsSemilinearBaseChange

variable {Φ φ α β hαβ}

/-- Invariance under isomorphisms. -/
theorem IsHomBaseChange.of_iso {y y' : C} (e : y ≅ y') (h : IsHomBaseChange Φ φ α β hαβ y) :
    IsHomBaseChange Φ φ α β hαβ y' := by
  let := homModule α y
  let := homModule α y'
  let := homModule β (Φ.obj y)
  let := homModule β (Φ.obj y')
  exact LinearMap.IsSemilinearBaseChange.of_equiv h _ (RingHom.id _) (RingHom.id _)
    (Preadditive.rightComp x e.hom) (Preadditive.rightComp (Φ.obj x) (Φ.map e.hom))
    Function.surjective_id (fun f => ⟨f ≫ e.inv, by simp [Preadditive.rightComp]⟩)
    ⟨fun f f' hf => (cancel_mono (Φ.map e.hom)).1 hf,
      fun f => ⟨f ≫ Φ.map e.inv, by
        simp [Preadditive.rightComp, Category.assoc, ← Functor.map_comp]⟩⟩
    (fun _ => rfl) (fun a f => Category.assoc _ _ _) (fun b f => Category.assoc _ _ _)
    fun f => (Φ.map_comp f e.hom).symm

/-- **Filtered colimits.** -/
theorem IsHomBaseChange.of_homCommutes {J : Type*} [Category J] [IsFilteredOrEmpty J] [Nonempty J]
    {F : J ⥤ C} {c : Limits.Cocone F} (hval : ∀ j, IsHomBaseChange Φ φ α β hαβ (F.obj j))
    (hx : HomCommutes (𝟭 C) c x) (hΦx : HomCommutes Φ c (Φ.obj x)) :
    IsHomBaseChange Φ φ α β hαβ c.pt := by
  let := φ.toAlgebra
  let (y : C) : Module A (x ⟶ y) := homModule α y
  let (y : C) : Module B (Φ.obj x ⟶ Φ.obj y) := homModule β (Φ.obj y)
  let g : ∀ y, (x ⟶ y) →ₛₗ[φ] (Φ.obj x ⟶ Φ.obj y) := homSemilinear Φ φ α β hαβ
  let post : ∀ {y y' : C}, (y ⟶ y') → ((x ⟶ y) →ₗ[A] (x ⟶ y')) := fun e =>
    { toFun := fun f => f ≫ e
      map_add' := fun _ _ => Preadditive.add_comp _ _ _ _ _ _
      map_smul' := fun a f => Category.assoc _ _ _ }
  let post' : ∀ {y y' : C}, (y ⟶ y') → ((Φ.obj x ⟶ Φ.obj y) →ₗ[B] (Φ.obj x ⟶ Φ.obj y')) :=
    fun e =>
    { toFun := fun f => f ≫ Φ.map e
      map_add' := fun _ _ => Preadditive.add_comp _ _ _ _ _ _
      map_smul' := fun a f => Category.assoc _ _ _ }
  have hnat : ∀ {y y' : C} (e : y ⟶ y') z,
      post' e ((g y).tensorLift z) = (g y').tensorLift ((post e).lTensor B z) :=
    fun e => LinearMap.tensorLift_lTensor (post e) (post' e) fun f => (Φ.map_comp f e).symm
  have hv : ∀ j, Function.Bijective (g (F.obj j)).tensorLift := fun j =>
    (LinearMap.isSemilinearBaseChange_iff _).1 (hval j)
  have hw : ∀ {j j' : J} (l : j ⟶ j') (z : B ⊗[A] (x ⟶ F.obj j)),
      (post (c.ι.app j')).lTensor B ((post (F.map l)).lTensor B z) =
        (post (c.ι.app j)).lTensor B z := fun {j j'} l z => by
    rw [← LinearMap.lTensor_comp_apply]
    refine congrArg (fun t => LinearMap.lTensor B t z) (LinearMap.ext fun f => ?_)
    exact (Category.assoc _ _ _).trans (congrArg (f ≫ ·) (c.w l))
  refine (LinearMap.isSemilinearBaseChange_iff (g c.pt)).2
    ⟨(injective_iff_map_eq_zero _).2 fun u hu => ?_, fun f => ?_⟩
  · obtain ⟨j, z, rfl⟩ : ∃ (j : J) (z : B ⊗[A] (x ⟶ F.obj j)),
        (post (c.ι.app j)).lTensor B z = u := by
      clear hu
      induction u using TensorProduct.induction_on with
      | zero => exact ⟨Classical.arbitrary J, 0, map_zero _⟩
      | tmul b f =>
        obtain ⟨j, f', rfl⟩ := hx.1 f
        exact ⟨j, b ⊗ₜ f', rfl⟩
      | add u v hu hv =>
        obtain ⟨j, z, rfl⟩ := hu
        obtain ⟨j', z', rfl⟩ := hv
        refine ⟨IsFiltered.max j j', (post (F.map (IsFiltered.leftToMax j j'))).lTensor B z +
          (post (F.map (IsFiltered.rightToMax j j'))).lTensor B z', ?_⟩
        rw [map_add, hw, hw]
    obtain ⟨j', l, hl⟩ := hΦx.2 j ((g (F.obj j)).tensorLift z) ((hnat _ z).trans hu)
    have : (post (F.map l)).lTensor B z = 0 :=
      (hv j').1 (((hnat _ z).symm.trans hl).trans (map_zero _).symm)
    rw [← hw l, this, map_zero]
  · obtain ⟨j, f', rfl⟩ := hΦx.1 f
    obtain ⟨z, rfl⟩ := (hv j).2 f'
    exact ⟨(post (c.ι.app j)).lTensor B z, (hnat _ z).symm⟩

end CategoryTheory

namespace InfinityCat

open SSet Simplicial MonoidalCategory CartesianMonoidalCategory

variable {C₀ C D : SSet.{u}} [Quasicategory D]
  [Preadditive ((truncation 2).obj C).HomotopyCategory]
  [Preadditive ((truncation 2).obj D).HomotopyCategory] {T : C ⟶ D}
  [(Truncated.mapHomotopyCategory ((truncation 2).map T)).Additive]
  {A B : Type*} [CommRing A] [CommRing B] {φ : A →+* B} {x : C _⦋0⦌}
  {α : A →+* End (Truncated.HomotopyCategory.mk (V := (truncation 2).obj C) x)}
  {β : B →+* End ((Truncated.mapHomotopyCategory ((truncation 2).map T)).obj
    (Truncated.HomotopyCategory.mk (V := (truncation 2).obj C) x))}
  {hαβ : ∀ a, (Truncated.mapHomotopyCategory ((truncation 2).map T)).map (α a) = β (φ a)}

/-- **Extension from the generators.**  For a functor preserving filtered colimits out of an
Ind-completion, and a compact object with compact image, base change of maps holds everywhere as
soon as it holds at the generators. -/
theorem isHomBaseChange_of_isIndCompletion {i : C₀ ⟶ C} (hi : IsIndCompletion.{w} i)
    (hT : PreservesFilteredColimits.{w} T)
    (hx : SSet.IsCardinalCompact.{w} Cardinal.aleph0 x)
    (hTx : SSet.IsCardinalCompact.{w} Cardinal.aleph0 (T.app _ x))
    (hval : ∀ b, IsHomBaseChange (Truncated.mapHomotopyCategory ((truncation 2).map T)) φ α β hαβ
      (Truncated.HomotopyCategory.mk (i.app _ b)))
    (y : C _⦋0⦌) :
    IsHomBaseChange (Truncated.mapHomotopyCategory ((truncation 2).map T)) φ α β hαβ
      (Truncated.HomotopyCategory.mk y) := by
  obtain ⟨_, _, -, -, -, hgen⟩ := hi
  refine hgen (fun y => IsHomBaseChange (Truncated.mapHomotopyCategory ((truncation 2).map T))
    φ α β hαβ (Truncated.HomotopyCategory.mk y)) hval (fun K hK p c hKf hc hp => ?_) y
  have := hKf.1
  have := isFilteredOrEmpty_homotopyCategory hKf
  obtain ⟨k₀⟩ := SSet.IsCardinalFiltered.nonempty_vertex le_rfl hKf
  have : Nonempty ((truncation 2).obj K).HomotopyCategory :=
    ⟨Truncated.HomotopyCategory.mk k₀⟩
  have hh := isColimitCocone_of_sset hc
  have hTh := (mapsToColimit_iff_isColimitCocone T c).1 (hT K hK p c hKf hc)
  refine IsHomBaseChange.of_homCommutes (c := hoCocone (coconeCylinder c) hh.1) (fun j => ?_)
    (homCommutes_of_isCardinalCompact hKf hh hx) ?_
  · obtain ⟨k, rfl⟩ := Truncated.HomotopyCategory.mk_surjective j
    have hk : (ι₀ ≫ coconeCylinder c).app _ k = p.app _ k := by rw [ι₀_coconeCylinder]
    show IsHomBaseChange _ φ α β hαβ
      (Truncated.HomotopyCategory.mk ((ι₀ ≫ coconeCylinder c).app _ k))
    rw [hk]
    exact hp k
  · exact HomCommutes.of_natIso (Functor.rightUnitor _)
      ((homCommutes_mapHomotopyCategory_comp_iff T (𝟭 _) hh.1 hTh.1).2
        (homCommutes_of_isCardinalCompact hKf hTh hTx))

end InfinityCat
