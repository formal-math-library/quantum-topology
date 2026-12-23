import Canon.InfinityCat.PowerFunctor
import Canon.AlgebraicTopology.Quasicategory.OpDuality
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.ColimitHigher
import Canon.Lemmas.InfinityCat.ColimitTwoCocycles
import Canon.Lemmas.InfinityCat.NerveColimit
import Canon.Lemmas.InfinityCat.NervePrism
import Canon.Lemmas.InfinityCat.NerveQCat
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.Order.Lattice

/-!
# Tests for powers of an object of an ∞-category

* In the nerve of a category a power functor of `c` is a functor that takes the point to an object isomorphic
  to `c` and the points of a finite set to product projections
  (`isPowerFunctor_nerveMap_iff`); morphisms into its value at a finite set `I` are the families
  of morphisms into `c` indexed by `I`, naturally in `I` (`powerFunctor_hom_bijective`).
* Every object of a category with finite products has a power functor, and any two are
  isomorphic (`exists_isPowerFunctor`, `isPowerFunctor_unique`).
* The identity of the opposite of the category of finite sets is a power functor of the point,
  with the set of `k + 1` elements in degree `k` of its simplicial power
  (`isPowerFunctor_id`, `simplicialPower_id`).
* A category without a terminal object has no power functor; a constant functor is a power
  functor only when the object is terminal (`not_isPowerFunctor_discrete`,
  `not_isPowerFunctor_const`).
* The simplicial power has `c` in degree zero, the products of `k + 1` copies of `c` in degree
  `k`, and the `i`-th face forgets the `i`-th factor (`simplicialPower_nerveMap`,
  `simplicialPower_degree`, `simplicialPower_face`).
* In a contractible simplicial set that is no nerve every functor taking the point to `c` is a
  power functor (`isPowerFunctor_twoCochains`).
-/

namespace InfinityCat

open CategoryTheory SSet Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory

universe u

open FintypeCat HigherCat

variable {D : Type u} [SmallCategory D]

private theorem pointsCocone_nerveMap (G : Skeleton.{u}ᵒᵖ ⥤ D) (n : ℕ) :
    pointsCocone (nerveMap G) n =
      nerveCocone (G.rightOp.mapCocone (pointsCofan n)) ≫ (nerveOppositeIso D).hom := by
  rw [← nerveCocone_comp_nerveMap, Category.assoc]
  rfl

/-- In the nerve of a category, `IsPowerFunctor` is the notion of ordinary category theory: the
point goes to `c` and the images of the points of a finite set are product projections. -/
theorem isPowerFunctor_nerveMap_iff (c : D) (G : Skeleton.{u}ᵒᵖ ⥤ D) :
    IsPowerFunctor (nerveEquiv.symm c) (nerveMap G) ↔
      Nonempty (G.obj (op (Skeleton.mk 1)) ≅ c) ∧
        ∀ n : ℕ, Nonempty (IsLimit (Fan.mk (G.obj (op (Skeleton.mk n)))
          fun i : ULift.{u} (Fin n) ↦
            G.map (point n i).op)) := by
  refine and_congr ⟨?_, ?_⟩ (forall_congr' ?_)
  · rintro ⟨f, g, l, ⟨h⟩, ⟨h'⟩⟩
    let f' : G.obj (op (Skeleton.mk 1)) ⟶ c := nerve.homEquiv f
    have h₁ : f' ≫ nerve.homEquiv g = 𝟙 _ :=
      (nerve.homEquiv_comp h).trans (nerve.homEquiv_id _)
    have h₂ : nerve.homEquiv l ≫ f' = 𝟙 _ :=
      (nerve.homEquiv_comp h').trans (nerve.homEquiv_id _)
    refine ⟨⟨f', nerve.homEquiv g, h₁, ?_⟩⟩
    have h₃ : nerve.homEquiv l = nerve.homEquiv g :=
      (Category.comp_id _).symm.trans ((congrArg (nerve.homEquiv l ≫ ·) h₁.symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans (Category.id_comp _))))
    exact h₃ ▸ h₂
  · rintro ⟨f⟩
    have h : (nerveMap G).app (op ⦋0⦌) (nerveEquiv.symm (op (Skeleton.mk 1))) =
        nerveEquiv.symm (G.obj (op (Skeleton.mk 1))) := nerveEquiv.injective rfl
    rw [h]
    exact ⟨nerve.edgeMk f.hom, isInvertibleEdge_edgeMk_of_isIso f.hom⟩
  intro n
  rw [pointsCocone_nerveMap]
  have hx : (nerveOppositeIso D).hom.app (op ⦋0⦌)
      (nerveEquiv.symm (G.rightOp.mapCocone (pointsCofan n)).pt) =
      opObjEquiv.symm ((nerveMap G).app (op ⦋0⦌) (nerveEquiv.symm (op (Skeleton.mk n)))) := by
    refine opObjEquiv.injective (nerveEquiv.injective ?_)
    rfl
  rw [← hx]
  refine (isColimitCocone_comp_iso_iff (nerveOppositeIso D).hom _ _).trans
    ((isColimitCocone_nerveCocone_iff _).trans ?_)
  constructor
  · rintro ⟨h⟩
    refine ⟨Fan.IsLimit.mk _ (fun s ↦ (h.desc ⟨op s.pt, Discrete.natTrans fun j ↦
      (s.proj j.as).op⟩).unop) (fun s i ↦ ?_) fun s m hm ↦ ?_⟩
    · exact Quiver.Hom.op_inj (h.fac ⟨op s.pt, Discrete.natTrans fun j ↦ (s.proj j.as).op⟩ ⟨i⟩)
    · exact Quiver.Hom.op_inj (h.uniq ⟨op s.pt, Discrete.natTrans fun j ↦ (s.proj j.as).op⟩
        m.op fun j ↦ Quiver.Hom.unop_inj (hm j.as))
  · rintro ⟨h⟩
    let β (s : Cocone (Discrete.functor (fun _ : ULift.{u} (Fin n) ↦ Skeleton.mk.{u} 1) ⋙
        G.rightOp)) (i : ULift.{u} (Fin n)) : unop s.pt ⟶ G.obj (op (Skeleton.mk 1)) :=
      (s.ι.app ⟨i⟩).unop
    refine ⟨{ desc := fun s ↦ (Fan.IsLimit.lift h (β s)).op
              fac := fun s j ↦ ?_
              uniq := fun s m hm ↦ ?_ }⟩
    · obtain ⟨i⟩ := j
      exact Quiver.Hom.unop_inj (Fan.IsLimit.fac h (β s) i)
    · exact Quiver.Hom.unop_inj (Fan.IsLimit.hom_ext h _ _ fun i ↦
        (congrArg Quiver.Hom.unop (hm ⟨i⟩)).trans (Fan.IsLimit.fac h (β s) i).symm)

/-- For a power functor in the nerve of a category, the morphisms into its value at a finite set
are the families of morphisms into `c` indexed by the set, naturally in the set. -/
theorem powerFunctor_hom_bijective (G : Skeleton.{u}ᵒᵖ ⥤ D)
    (hG : IsPowerFunctor (nerveEquiv.symm (G.obj (op (Skeleton.mk 1)))) (nerveMap G)) (d : D) :
    (∀ n : ℕ, Function.Bijective fun (f : d ⟶ G.obj (op (Skeleton.mk n)))
        (i : ULift.{u} (Fin n)) ↦
          f ≫ G.map (point n i).op) ∧
      ∀ (m n : ℕ) (g : Skeleton.mk.{u} m ⟶ Skeleton.mk n) (f : d ⟶ G.obj (op (Skeleton.mk n)))
        (i : ULift.{u} (Fin m)),
        (f ≫ G.map g.op) ≫ G.map (point m i).op =
          f ≫ G.map (point n (g i)).op := by
  refine ⟨fun n ↦ ?_, fun m n g f i ↦ ?_⟩
  · obtain ⟨h⟩ := ((isPowerFunctor_nerveMap_iff _ G).1 hG).2 n
    exact ⟨fun f f' e ↦ Fan.IsLimit.hom_ext h _ _ fun i ↦ congrFun e i,
      fun β ↦ ⟨Fan.IsLimit.lift h β, funext fun i ↦ Fan.IsLimit.fac h β i⟩⟩
  · rw [Category.assoc, ← G.map_comp]
    rfl

section Existence

variable [HasFiniteProducts D]

/-- The functor `n ↦ c^n` from chosen products. -/
private noncomputable def chosenPower (c : D) : Skeleton.{u}ᵒᵖ ⥤ D where
  obj I := ∏ᶜ fun _ : ULift.{u} (Fin I.unop.len) ↦ c
  map g := Pi.lift fun j ↦ Pi.π (fun _ : ULift.{u} (Fin _) ↦ c) (g.unop j)
  map_id I := Pi.hom_ext _ _ fun j ↦ by
    erw [Pi.lift_π, Category.id_comp]
    rfl
  map_comp f g := Pi.hom_ext _ _ fun j ↦ by
    rw [Category.assoc, Pi.lift_π, Pi.lift_π, Pi.lift_π]
    rfl

/-- Every object of a category with finite products has a power functor. -/
theorem exists_isPowerFunctor (c : D) :
    ∃ F : nerve Skeleton.{u}ᵒᵖ ⟶ nerve D, IsPowerFunctor (nerveEquiv.symm c) F := by
  let one : Skeleton.{u}ᵒᵖ := op (Skeleton.mk 1)
  let i₀ : ULift.{u} (Fin 1) := ⟨0⟩
  have : Unique (ULift.{u} (Fin 1)) := ⟨⟨i₀⟩, fun j ↦ ULift.ext _ _ (Subsingleton.elim _ _)⟩
  refine ⟨nerveMap (chosenPower c), (isPowerFunctor_nerveMap_iff c _).2
    ⟨⟨productUniqueIso fun _ : ULift.{u} (Fin 1) ↦ c⟩, fun n ↦ ⟨?_⟩⟩⟩
  let P := chosenPower c
  have hπ (j : ULift.{u} (Fin n)) :
      P.map (point n j).op ≫ Pi.π (fun _ : ULift.{u} (Fin 1) ↦ c) i₀ =
        Pi.π (fun _ : ULift.{u} (Fin n) ↦ c) j := Pi.lift_π _ _
  have hbij (d : D) : Function.Bijective fun (f : d ⟶ P.obj (op (Skeleton.mk n)))
      (j : ULift.{u} (Fin n)) ↦ f ≫ P.map (point n j).op := by
    refine ⟨fun f f' h ↦ Pi.hom_ext _ _ fun j ↦ ?_, fun β ↦
      ⟨Pi.lift fun j ↦ β j ≫ Pi.π _ i₀, funext fun j ↦ Pi.hom_ext _ _ fun k ↦ ?_⟩⟩
    · have h' := congrArg (· ≫ Pi.π _ i₀) (congrFun h j)
      exact (congrArg (f ≫ ·) (hπ j).symm).trans (((Category.assoc _ _ _).symm.trans h').trans
        ((Category.assoc _ _ _).trans (congrArg (f' ≫ ·) (hπ j))))
    · obtain rfl : k = i₀ := ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _)
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hπ j)).trans (Pi.lift_π _ _))
  let E (d : D) := Equiv.ofBijective _ (hbij d)
  exact Fan.IsLimit.mk _ (fun s ↦ (E s.pt).symm fun i ↦ s.proj i)
    (fun s i ↦ congrFun ((E s.pt).apply_symm_apply fun i ↦ s.proj i) i)
    fun s m hm ↦ (E s.pt).eq_symm_apply.2 (funext fun i ↦ hm i)

end Existence

/-- Two power functors of the same object of a category are isomorphic. -/
theorem isPowerFunctor_unique {c : D} {G G' : Skeleton.{u}ᵒᵖ ⥤ D}
    (hG : IsPowerFunctor (nerveEquiv.symm c) (nerveMap G))
    (hG' : IsPowerFunctor (nerveEquiv.symm c) (nerveMap G')) : Nonempty (G ≅ G') := by
  obtain ⟨⟨h₁⟩, h⟩ := (isPowerFunctor_nerveMap_iff c G).1 hG
  obtain ⟨⟨h₁'⟩, h'⟩ := (isPowerFunctor_nerveMap_iff c G').1 hG'
  let a := (h₁ ≪≫ h₁'.symm).hom
  let b := (h₁ ≪≫ h₁'.symm).inv
  let v (n : ℕ) : G.obj (op (Skeleton.mk n)) ⟶ G'.obj (op (Skeleton.mk n)) :=
    Fan.IsLimit.lift (h' n).some fun i ↦
      G.map (point n i).op ≫ a
  let w (n : ℕ) : G'.obj (op (Skeleton.mk n)) ⟶ G.obj (op (Skeleton.mk n)) :=
    Fan.IsLimit.lift (h n).some fun i ↦
      G'.map (point n i).op ≫ b
  refine ⟨NatIso.ofComponents (fun I ↦ ⟨v I.unop.len, w I.unop.len, ?_, ?_⟩) fun {I J} g ↦ ?_⟩
  · refine Fan.IsLimit.hom_ext (h I.unop.len).some _ _ fun i ↦ ?_
    erw [Category.assoc, Fan.IsLimit.fac, ← Category.assoc, Fan.IsLimit.fac, Category.id_comp]
    exact (Category.assoc _ _ _).trans (by simp [a, b]; exact Category.comp_id _)
  · refine Fan.IsLimit.hom_ext (h' I.unop.len).some _ _ fun i ↦ ?_
    erw [Category.assoc, Fan.IsLimit.fac, ← Category.assoc, Fan.IsLimit.fac, Category.id_comp]
    exact (Category.assoc _ _ _).trans (by simp [a, b]; exact Category.comp_id _)
  · refine Fan.IsLimit.hom_ext (h' J.unop.len).some _ _ fun i ↦ ?_
    have hv (m : ℕ) (k : ULift.{u} (Fin m)) :
        v m ≫ G'.map (point m k).op = G.map (point m k).op ≫ a :=
      Fan.IsLimit.fac (h' m).some _ k
    have h₁ : (G.map g ≫ v J.unop.len) ≫ G'.map (point J.unop.len i).op =
        G.map (point I.unop.len (g.unop i)).op ≫ a :=
      ((Category.assoc _ _ _).trans (congrArg (G.map g ≫ ·) (hv _ i))).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ a) (G.map_comp _ _).symm))
    have h₂ : (v I.unop.len ≫ G'.map g) ≫ G'.map (point J.unop.len i).op =
        G.map (point I.unop.len (g.unop i)).op ≫ a :=
      (Category.assoc _ _ _).trans
        ((congrArg (v _ ≫ ·) (G'.map_comp _ _).symm).trans (hv I.unop.len (g.unop i)))
    exact h₁.trans h₂.symm

/-- A category of two objects and their identities has no power functor: the empty power would
be terminal. -/
theorem not_isPowerFunctor_discrete (c : Discrete Bool)
    (F : nerve Skeleton.{0}ᵒᵖ ⟶ nerve (Discrete Bool)) :
    ¬ IsPowerFunctor (nerveEquiv.symm c) F := by
  rw [← nerveMap_functorOfNerveMap F]
  intro hF
  obtain ⟨h⟩ := ((isPowerFunctor_nerveMap_iff c _).1 hF).2 0
  have hb (d : Discrete Bool) := Discrete.eq_of_hom
    (Fan.IsLimit.lift h (A := d) fun i ↦ i.down.elim0)
  have h₀ := hb ⟨false⟩
  have h₁ := hb ⟨true⟩
  exact Bool.false_ne_true (h₀.trans h₁.symm)

/-- A constant functor at an object that is not terminal is no power functor: the value at the
empty set has to be terminal. -/
theorem not_isPowerFunctor_const :
    ¬ IsPowerFunctor (nerveEquiv.symm (false : Bool))
      (nerveMap ((Functor.const Skeleton.{0}ᵒᵖ).obj (false : Bool))) := by
  intro hF
  obtain ⟨h⟩ := ((isPowerFunctor_nerveMap_iff _ _).1 hF).2 0
  exact absurd (leOfHom (Fan.IsLimit.lift h (A := (true : Bool)) fun i ↦ i.down.elim0))
    (by decide)

/-- The identity is a power functor of the point: in finite sets the set with `n` elements is the
coproduct of its points. -/
theorem isPowerFunctor_id :
    IsPowerFunctor (nerveEquiv.symm (op (Skeleton.mk.{u} 1)))
      (nerveMap (𝟭 Skeleton.{u}ᵒᵖ)) := by
  refine (isPowerFunctor_nerveMap_iff (op (Skeleton.mk.{u} 1)) (𝟭 _)).2 ⟨⟨Iso.refl _⟩, fun n ↦ ⟨?_⟩⟩
  refine Fan.IsLimit.mk _
    (fun s ↦ Quiver.Hom.op
      (show Skeleton.mk n ⟶ s.pt.unop from fun i ↦ (s.proj i).unop ⟨(0 : Fin 1)⟩))
    (fun s i ↦ Quiver.Hom.unop_inj (funext fun j ↦ ?_)) fun s m hm ↦
      Quiver.Hom.unop_inj (funext fun i ↦ congrFun (congrArg Quiver.Hom.unop (hm i)) ⟨(0 : Fin 1)⟩)
  obtain rfl : j = ⟨(0 : Fin 1)⟩ := ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _)
  rfl

/-- The simplicial power of the point in the opposite of finite sets is the set of `k + 1`
elements in degree `k`. -/
theorem simplicialPower_id (k : ℕ) :
    nerveEquiv ((simplicialPower (nerveMap (𝟭 Skeleton.{u}ᵒᵖ))).app (op ⦋0⦌)
      (nerveEquiv.symm (AsSmall.up.obj (op ⦋k⦌)))) = op (Skeleton.mk (k + 1)) :=
  rfl

/-- In the nerve of a category the simplicial power is the restriction of the functor along
`[k] ↦ {0, …, k}`. -/
theorem simplicialPower_nerveMap (G : Skeleton.{u}ᵒᵖ ⥤ D) :
    simplicialPower (nerveMap G) =
      nerveMap (AsSmall.down ⋙ simplexToFin.op ⋙ G) :=
  rfl

/-- The simplicial power of `c` is equivalent to `c` in degree zero and, in degree `k`, the
product of `k + 1` copies of it. -/
theorem simplicialPower_degree {C : SSet.{u}} {c : C _⦋0⦌}
    {F : nerve Skeleton.{u}ᵒᵖ ⟶ C} (hF : IsPowerFunctor c F) :
    (∃ e : Edge ((simplicialPower F).app (op ⦋0⦌)
        (nerveEquiv.symm (AsSmall.up.obj (op ⦋0⦌)))) c, IsInvertibleEdge e) ∧
      ∀ k : ℕ, IsColimitCocone (pointsCocone F (k + 1))
        (opObjEquiv.symm ((simplicialPower F).app (op ⦋0⦌)
          (nerveEquiv.symm (AsSmall.up.obj (op ⦋k⦌))))) := by
  have key (k : ℕ) :
      (simplicialPower F).app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj (op ⦋k⦌))) =
        F.app (op ⦋0⦌) (nerveEquiv.symm (op (Skeleton.mk (k + 1)))) :=
    congrArg _ (nerveEquiv.injective rfl)
  exact ⟨(key 0).symm ▸ hF.1, fun k ↦ (key k).symm ▸ hF.2 (k + 1)⟩

/-- The `i`-th face of the simplicial power forgets the `i`-th factor: followed by the `j`-th
projection it is the projection to the factor `j` counted with `i` left out. -/
theorem simplicialPower_face (G : Skeleton.{u}ᵒᵖ ⥤ D) (k : ℕ) (i : Fin (k + 2))
    (j : Fin (k + 1)) :
    (simplexToFin.op ⋙ G).map (SimplexCategory.δ i).op ≫
        G.map (point (k + 1) ⟨j⟩).op =
      G.map (point (k + 2) ⟨i.succAbove j⟩).op := by
  exact (G.map_comp _ _).symm

/-- Outside nerves: in the contractible simplicial set of all `2`-cochains every functor taking
the point to `c` is a power functor of `c`. -/
theorem isPowerFunctor_twoCochains (c : twoCochains _⦋0⦌)
    (F : nerve Skeleton.{0}ᵒᵖ ⟶ twoCochains)
    (h : F.app (op ⦋0⦌) (nerveEquiv.symm (op (Skeleton.mk 1))) = c) : IsPowerFunctor c F := by
  subst h
  refine ⟨⟨Edge.id _, Edge.id _, Edge.id _, ⟨Edge.CompStruct.idCompId _⟩,
    ⟨Edge.CompStruct.idCompId _⟩⟩, fun n ↦ isColimitCocone_of_trivialFibrations_toUnit
    (trivialFibrations_toUnit_op trivialFibrations_toUnit_twoCochains) ?_⟩
  refine ((ι₁_nerveCocone_assoc _ _).trans (const_comp _ _)).trans ?_
  rfl

end InfinityCat
