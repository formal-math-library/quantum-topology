import Canon.DerivedGeometry.DG.OperatorCategory
import Canon.DerivedGeometry.DG.GroundAlgebra
import Canon.DerivedGeometry.DG.RestrictScalars
import Canon.Lemmas.DerivedGeometry.DGExamples.OddGenerator
import Mathlib.CategoryTheory.FiberedCategory.Cocartesian

/-!
# Checks of the operator category of dg modules

The product of a commutative dg algebra is a map from two copies of it to one, which the exchange
of the two copies turns into itself; the functors to algebras and to positions give back the
parts of a map; no map out of the empty tuple has the odd generator of the dual numbers as value,
since such a value is a cycle of degree zero, while the unit is one; every map of algebras is the
component of a map of single copies over it.  A map with one input commutes with the
differentials, so the linear projection of the odd dual numbers onto their scalars, which keeps all
degrees, is no map.  An inert map of positions has a strongly coCartesian lift, whose components
are identities and whose target keeps the modules at the positions that are not forgotten.
-/

namespace DerivedGeometry.OperatorCategorySanity

universe u v

open CategoryTheory InfinityCat Koszul
open DGExamples (oddDual oddEps d_oddEps)

variable {k : Type v} [CommRing k] (A : CommDGAlgCat.{u} k)

/-- Copies of an algebra, as modules over it. -/
abbrev copies (n : ℕ) : ModuleTuple.{u} k :=
  ⟨A, FinPtd.of n, fun _ => DGModule.self A.obj⟩

/-- The value of a homogeneous element of an algebra over itself, in the algebra. -/
abbrev value {A : CommDGAlgCat.{u} k} (z : (DGModule.self A.obj).Homog) : A.obj.carrier :=
  z.val

/-- The positions over one position under the exchange. -/
theorem fibre_exchange : ∀ j : Fin 2,
    fibre (fun a : Fin 2 => some (Equiv.swap (0 : Fin 2) 1 a)) j = {Equiv.swap (0 : Fin 2) 1 j} := by
  decide

/-- All positions lie over the one position of the product. -/
theorem fibre_const : ∀ j : Fin 1, fibre (fun _ : Fin 2 => some (0 : Fin 1)) j = Finset.univ := by
  decide

/-- The exchange of two copies. -/
def exchange : copies A 2 ⟶ copies A 2 where
  algHom := 𝟙 A
  indexHom := fun a => some (Equiv.swap (0 : Fin 2) 1 a)
  maps j := MultilinearMap.proj _ (Equiv.swap (0 : Fin 2) 1 j) _ (fibre_exchange j)

/-- The product of a commutative dg algebra is a map of two copies to one, and it is not changed
by the exchange: the composite carries the sign that graded commutativity takes away. -/
theorem exists_product :
    ∃ m : copies A 2 ⟶ copies A 1,
      (∀ x, (m.maps (0 : Fin 1)).toFun x = value (x (0 : Fin 2)) * value (x (1 : Fin 2))) ∧
        ∀ x, ((exchange A ≫ m).maps (0 : Fin 1)).toFun x = (m.maps (0 : Fin 1)).toFun x := by
  let m : copies A 2 ⟶ copies A 1 :=
    { algHom := 𝟙 A
      indexHom := fun _ => some (0 : Fin 1)
      maps := fun j =>
        { toFun := fun x => value (x (0 : Fin 2)) * value (x (1 : Fin 2))
          mem' := fun x => by
            rw [fibre_const, Fin.sum_univ_two]
            exact SetLike.mul_mem_graded (A := A.obj.deg) (x (0 : Fin 2)).mem (x (1 : Fin 2)).mem
          congr' := fun h => by
            rw [h (0 : Fin 2) (by rw [fibre_const]; exact Finset.mem_univ _),
              h (1 : Fin 2) (by rw [fibre_const]; exact Finset.mem_univ _)]
          map_add' := fun {a} _ x n u v hu hv => by
            match a with
            | (0 : Fin 2) =>
              simp only [DGModule.slot, Function.update_self, ne_eq, Fin.reduceEq,
                not_false_eq_true, Function.update_of_ne]
              exact add_mul (R := A.obj.carrier) _ _ _
            | (1 : Fin 2) =>
              simp only [DGModule.slot, Function.update_self, ne_eq, Fin.reduceEq,
                not_false_eq_true, Function.update_of_ne]
              exact mul_add (R := A.obj.carrier) _ _ _
          map_smul' := fun {a} _ x e r hr => by
            match a with
            | (0 : Fin 2) =>
              simp [DGModule.slot, before, fibre_const]
              exact mul_assoc (G := A.obj.carrier) _ _ _
            | (1 : Fin 2) =>
              simp [DGModule.slot, before, fibre_const]
              show value (x (0 : Fin 2)) * (r * value (x (1 : Fin 2))) =
                ((e * (x (0 : Fin 2)).degree).negOnePow : ℤ) •
                  (r * (value (x (0 : Fin 2)) * value (x (1 : Fin 2))))
              rw [← mul_assoc, A.property (x (0 : Fin 2)).mem hr, ← mul_assoc, smul_mul_assoc,
                mul_comm e]
          d_apply' := fun x => by
            simp [fibre_const, Fin.sum_univ_two, DGModule.slot, before]
            refine (A.obj.d_mul (value (x (1 : Fin 2))) (x (0 : Fin 2)).mem).trans ?_
            congr 1
            exact (one_smul ℤ _).symm } }
  refine ⟨m, fun x => rfl, fun x => ?_⟩
  show ((crossing _ _ _).negOnePow : ℤ) • (value (x (1 : Fin 2)) * value (x (0 : Fin 2))) =
    value (x (0 : Fin 2)) * value (x (1 : Fin 2))
  have hc : crossing (fun a : Fin 2 => some (Equiv.swap (0 : Fin 2) 1 a)) Finset.univ
      (fun a => (x a).degree) = (x (0 : Fin 2)).degree * (x (1 : Fin 2)).degree := by
    simp [crossing, Fin.sum_univ_two, Crosses]
  refine Eq.trans ?_ (A.property (x (0 : Fin 2)).mem (x (1 : Fin 2)).mem).symm
  refine congrArg₂ (fun (s : ℤ) w => s • w) (congrArg (fun c : ℤ => (c.negOnePow : ℤ)) ?_) rfl
  refine Eq.trans (congrArg (fun S => crossing _ S _) ?_) hc
  exact fibre_const 0

/-- The functor to algebras gives back the map of algebras. -/
theorem toAlgebra_map {X Y Z : ModuleTuple.{u} k} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ModuleTuple.toAlgebra.map (f ≫ g) = f.algHom ≫ g.algHom :=
  rfl

/-- The functor to pointed finite sets gives back the map of positions. -/
theorem toFinPtd_map {X Y Z : ModuleTuple.{u} k} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ModuleTuple.toFinPtd.map (f ≫ g) = f.indexHom ≫ g.indexHom :=
  rfl

/-- Every algebra has tuples without positions. -/
theorem exists_empty_tuple :
    ∃ X : ModuleTuple.{u} k, X.alg = A ∧ X.index.card = 0 :=
  ⟨⟨A, FinPtd.of 0, fun j => Fin.elim0 j⟩, rfl, rfl⟩

/-- Forgetting a position is a map. -/
theorem exists_forget :
    ∃ f : copies A 1 ⟶ copies A 0, f.indexHom = fun _ => none :=
  ⟨{ algHom := 𝟙 A, indexHom := fun _ => none, maps := fun j => Fin.elim0 j }, rfl⟩

/-- A map out of the empty tuple has no odd generator as its value. -/
theorem no_eps_from_empty :
    ¬ ∃ f : copies oddDual 0 ⟶ copies oddDual 1,
      (f.maps (0 : Fin 1)).toFun (fun a => a.elim0) = oddEps := by
  rintro ⟨f, hf⟩
  have h := (f.maps (0 : Fin 1)).d_apply' (fun a => a.elim0)
  rw [hf, Finset.sum_eq_zero fun a _ => Fin.elim0 a] at h
  have h' : oddDual.obj.d oddEps = 0 := h
  rw [d_oddEps] at h'
  exact one_ne_zero (α := ℚ) (congrArg TrivSqZeroExt.fst h')

/-- The empty product: the unit is a map from the empty tuple to one copy. -/
theorem exists_unit :
    ∃ f : copies A 0 ⟶ copies A 1, f.algHom = 𝟙 A ∧
      (f.maps (0 : Fin 1)).toFun (fun a => a.elim0) = (1 : A.obj.carrier) :=
  ⟨{ algHom := 𝟙 A
     indexHom := fun a => a.elim0
     maps := fun _ =>
      { toFun := fun _ => (1 : A.obj.carrier)
        mem' := fun _ => by
          rw [Finset.sum_eq_zero fun a _ => Fin.elim0 a]
          exact A.obj.gradedAlgebra.toGradedMonoid.one_mem
        congr' := fun _ => rfl
        map_add' := fun {a} => Fin.elim0 a
        map_smul' := fun {a} => Fin.elim0 a
        d_apply' := fun _ => by
          rw [Finset.sum_eq_zero fun a _ => Fin.elim0 a]
          have h := A.obj.d_mul (1 : A.obj.carrier) (SetLike.GradedOne.one_mem (A := A.obj.deg))
          simp at h
          exact h } }, rfl, rfl⟩

/-- The single position lies over itself. -/
theorem fibre_single : ∀ j : Fin 1, fibre (fun _ : Fin 1 => some (0 : Fin 1)) j = {0} := by
  decide

/-- A map of algebras is a map of single copies over itself: components are semilinear along the
map of algebras, which may be any map. -/
theorem exists_along {A B : CommDGAlgCat.{u} k} (φ : A ⟶ B) :
    ∃ f : copies A 1 ⟶ copies B 1, f.algHom = φ ∧
      ∀ x, (f.maps (0 : Fin 1)).toFun x = φ.hom.toAlgHom (value (x (0 : Fin 1))) :=
  ⟨{ algHom := φ
     indexHom := fun _ => some (0 : Fin 1)
     maps := fun j => MultilinearMap.ofSemilinear φ.hom _ (0 : Fin 1) (fibre_single j)
      (DGModule.self B.obj) φ.hom.toAlgHom.toLinearMap.toAddMonoidHom
      (fun hu => φ.hom.map_mem hu) (fun r u => map_mul φ.hom.toAlgHom r u)
      fun u => φ.hom.map_d u }, rfl, fun _ => rfl⟩

/-- Where one position lies over a target position the component commutes with the
differentials. -/
theorem unary_commutes_d {X Y : ModuleTuple.{u} k} (f : X ⟶ Y) {a : Fin X.index.card}
    {j : Fin Y.index.card} (h : fibre f.indexHom j = {a}) (x : ∀ b, (X.obj b).Homog) :
    (Y.obj j).d ((f.maps j).toFun x) =
      (f.maps j).toFun (DGModule.slot x a (x a).boundary) := by
  have hd := (f.maps j).d_apply' x
  rw [Finset.sum_congr h fun _ _ => rfl, Finset.sum_singleton] at hd
  simpa [before, h] using hd

section Projection

/-- The unit of the odd dual numbers. -/
noncomputable def oddUnit : groundDGAlgCat ℚ ⟶ oddDual.obj where
  toAlgHom := Algebra.ofId ℚ oddDual.obj.carrier
  map_mem {n x} hx := by
    by_cases hn : n = 0
    · subst hn
      exact DGExamples.mem_oddGrading_zero.2 rfl
    · rw [eq_zero_of_mem_groundDeg ℚ hn hx, map_zero]
      exact zero_mem _
  map_d x := by
    change Algebra.ofId ℚ (DualNumber ℚ) 0 = DGExamples.oddDifferential (algebraMap ℚ _ x)
    rw [map_zero, DGExamples.oddDifferential_apply, TrivSqZeroExt.algebraMap_eq_inl,
      TrivSqZeroExt.snd_inl, TrivSqZeroExt.inl_zero]

/-- The odd dual numbers as a complex over the ground field, in one position. -/
noncomputable abbrev oddComplex : ModuleTuple.{0} ℚ :=
  ⟨groundAlgebra ℚ, FinPtd.of 1,
    fun _ => DGModule.restrictScalars oddUnit (DGModule.self oddDual.obj)⟩

/-- The projection onto the scalars. -/
noncomputable def scalarPart : oddDual.obj.carrier →ₗ[ℚ] oddDual.obj.carrier :=
  (Algebra.linearMap ℚ (DualNumber ℚ)).comp (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toLinearMap

/-- The projection onto the scalars keeps the degrees. -/
theorem scalarPart_mem {n : ℤ} {x : oddDual.obj.carrier} (hx : x ∈ oddDual.obj.deg n) :
    scalarPart x ∈ oddDual.obj.deg n := by
  by_cases h0 : n = 0
  · subst h0
    exact ⟨_, rfl⟩
  · suffices h : TrivSqZeroExt.fst (x : DualNumber ℚ) = 0 by
      change algebraMap ℚ (DualNumber ℚ) (TrivSqZeroExt.fst (x : DualNumber ℚ)) ∈ _
      rw [h, map_zero]
      exact zero_mem _
    by_cases h1 : n = 1
    · subst h1
      exact DGExamples.mem_oddGrading_one.1 hx
    · rw [(Submodule.mem_bot ℚ).1 ((DGExamples.oddGrading_eq_bot h0 h1).le hx)]
      rfl

/-- A map that is linear and of degree zero without commuting with the differentials is
excluded: no endomorphism of the complex has the projection onto the scalars as its values. -/
theorem no_scalarPart :
    ¬ ∃ f : oddComplex ⟶ oddComplex, f.indexHom = some ∧
      ∀ x, (f.maps (0 : Fin 1)).toFun x = scalarPart (x (0 : Fin 1)).val := by
  rintro ⟨f, hi, hf⟩
  have h0 : fibre f.indexHom (0 : Fin 1) = {(0 : Fin 1)} := by rw [hi]; decide
  have h := unary_commutes_d f h0 fun _ => ⟨1, oddEps, DGExamples.oddEps_mem⟩
  rw [hf, hf] at h
  simp only [DGModule.slot, Function.update_self, DGModule.Homog.boundary_val] at h
  change oddDual.obj.d (scalarPart oddEps) = scalarPart (oddDual.obj.d oddEps) at h
  rw [d_oddEps] at h
  simp [scalarPart, oddEps] at h
  exact zero_ne_one (α := ℚ) (congrArg TrivSqZeroExt.fst h)

end Projection

section Lifts

variable {X : ModuleTuple.{u} k} {n : FinPtd.{u}} (α : X.index ⟶ n) (hα : ∀ j, ∃! a, α a = some j)

/-- The position over a position of the target of an inert map. -/
noncomputable def lift (j : Fin n.card) : Fin X.index.card :=
  (hα j).choose

/-- The position over `j` goes to `j`. -/
theorem map_lift (j : Fin n.card) : α (lift α hα j) = some j :=
  (hα j).choose_spec.1

/-- It is the only such position. -/
theorem lift_eq {a : Fin X.index.card} {j : Fin n.card} (h : α a = some j) :
    lift α hα j = a :=
  ((hα j).choose_spec.2 a h).symm

/-- Different positions have different positions over them. -/
theorem lift_injective : Function.Injective (lift α hα) := fun i j h =>
  Option.some_injective _ (by rw [← map_lift α hα i, ← map_lift α hα j, h])

/-- The modules at the positions that are not forgotten. -/
noncomputable abbrev pushed : ModuleTuple.{u} k :=
  ⟨X.alg, n, fun j => X.obj (lift α hα j)⟩

/-- The lift of an inert map. -/
noncomputable def push : X ⟶ pushed α hα where
  algHom := 𝟙 X.alg
  indexHom := α
  maps j := MultilinearMap.proj X.obj (lift α hα j) (fibre α j) <| by
    ext a
    rw [mem_fibre, Finset.mem_singleton]
    exact ⟨fun h => (lift_eq α hα h).symm, fun h => h ▸ map_lift α hα j⟩

/-- The component of the section of the lift at the position over `j`. -/
noncomputable def pullAt (j : Fin n.card) {a : Fin X.index.card} (h : lift α hα j = a) :
    MultilinearMap (𝟙 X.alg.obj) (pushed α hα).obj (fibre (fun i => some (lift α hα i)) a)
      (X.obj a) := by
  subst h
  refine MultilinearMap.proj (pushed α hα).obj j _ ?_
  ext i
  rw [mem_fibre, Finset.mem_singleton, Option.some_inj]
  exact (lift_injective α hα).eq_iff

/-- The vanishing component at a forgotten position. -/
def zeroMap {A B : DGAlgCat.{u} k} (φ : A ⟶ B) {p : ℕ} (M : Fin p → DGModule A)
    (S : Finset (Fin p)) (N : DGModule B) : MultilinearMap φ M S N where
  toFun _ := 0
  mem' _ := zero_mem _
  congr' _ := rfl
  map_add' _ _ _ _ _ _ _ := (add_zero 0).symm
  map_smul' _ _ _ _ _ := by rw [smul_zero, smul_zero]
  d_apply' _ := by simp

/-- The section of the lift, zero at the forgotten positions. -/
noncomputable def pull : pushed α hα ⟶ X where
  algHom := 𝟙 X.alg
  indexHom := fun j => some (lift α hα j)
  maps a :=
    open Classical in
    if h : ∃ j, lift α hα j = a then pullAt α hα h.choose h.choose_spec
    else zeroMap _ _ _ _

/-- The section is the identity of each module that is not forgotten. -/
theorem pull_apply (j : Fin n.card) (y : ∀ i, ((pushed α hα).obj i).Homog) :
    ((pull α hα).maps (lift α hα j)).toFun y = (y j).val := by
  have key : ∀ i (h : lift α hα i = lift α hα j),
      (pullAt α hα i h).toFun y = (y j).val := fun i h => by
    obtain rfl := lift_injective α hα h
    rfl
  have h : ∃ i, lift α hα i = lift α hα j := ⟨j, rfl⟩
  simp only [pull, dif_pos h]
  exact key _ _

/-- The section followed by the lift is the identity. -/
theorem pull_push : pull α hα ≫ push α hα = 𝟙 (pushed α hα) := by
  refine ModuleTuple.Hom.ext (Category.id_comp _) (funext fun j => map_lift α hα j)
    fun j y => ?_
  change (Int.negOnePow (crossing _ _ _) : ℤ) •
    ((pull α hα).maps (lift α hα j)).toFun y = (y j).val
  rw [crossing_eq_zero, Int.negOnePow_zero, Units.val_one, one_smul, pull_apply]
  intro a ha b hb h
  have key : ∀ c, c ∈ fibre ((pull α hα).indexHom ≫ α : n ⟶ n) j → c = j := fun c hc => by
    have h : α (lift α hα c) = some j := (mem_fibre (α := (pull α hα).indexHom ≫ α)).1 hc
    exact Option.some_injective _ ((map_lift α hα c).symm.trans h)
  exact (key a ha ▸ key b hb ▸ h.1).false

/-- A map over a composite with the inert map factors through the lift. -/
theorem push_pull {Z : ModuleTuple.{u} k} (g : n ⟶ Z.index) (f : X ⟶ Z)
    (hf : f.indexHom = α ≫ g) :
    (pull α hα ≫ f).indexHom = g ∧ push α hα ≫ pull α hα ≫ f = f := by
  have hg : (pull α hα ≫ f).indexHom = g := funext fun j => by
    change f.indexHom (lift α hα j) = g j
    rw [hf]
    change (α (lift α hα j)).bind g = g j
    rw [map_lift α hα j]
    rfl
  refine ⟨hg, ?_⟩
  rw [← Category.assoc]
  refine ModuleTuple.Hom.ext ?_ ?_ fun l x => ?_
  · exact (congrArg (· ≫ f.algHom) (Category.id_comp _)).trans (Category.id_comp _)
  · refine Eq.trans (Category.assoc _ _ _) ?_
    exact (congrArg (α ≫ ·) hg).trans hf.symm
  · change (Int.negOnePow (crossing _ _ _) : ℤ) • (f.maps l).toFun _ = _
    rw [crossing_eq_zero]
    · rw [Int.negOnePow_zero, Units.val_one, one_smul]
      refine (f.maps l).congr' fun a ha => ?_
      obtain ⟨j, hj⟩ : ∃ j, α a = some j := by
        rw [mem_fibre, hf] at ha
        change (α a).bind g = _ at ha
        exact ⟨_, (Option.bind_eq_some_iff.1 ha).choose_spec.1⟩
      obtain rfl := lift_eq α hα hj
      have hfib : fibre ((push α hα ≫ pull α hα).indexHom) (lift α hα j) = {lift α hα j} := by
        ext b
        rw [mem_fibre, Finset.mem_singleton]
        change (α b).bind _ = _ ↔ _
        constructor
        · intro h
          obtain ⟨i, hi, hi'⟩ := Option.bind_eq_some_iff.1 h
          rw [← lift_eq α hα hi]
          exact Option.some_injective _ hi'
        · rintro rfl
          rw [map_lift α hα j]
          rfl
      refine DGModule.Homog.ext ?_ ?_
      · exact (Finset.sum_congr hfib fun _ _ => rfl).trans (Finset.sum_singleton _ _)
      · change (Int.negOnePow (crossing _ _ _) : ℤ) •
          ((pull α hα).maps (lift α hα j)).toFun _ = _
        rw [crossing_eq_zero, Int.negOnePow_zero, Units.val_one, one_smul, pull_apply]
        · rfl
        · intro b hb c hc h
          have key : ∀ d, d ∈ fibre (push α hα ≫ pull α hα).indexHom (lift α hα j) →
              d = lift α hα j := fun d hd => Finset.mem_singleton.1 (hfib ▸ hd)
          exact (key b hb ▸ key c hc ▸ h.1).false
    · rintro a - b - ⟨hab, i, i', hi, hi', h⟩
      have key : ∀ c i, (push α hα ≫ pull α hα).indexHom c = some i → i = c := fun c i hc => by
        change (α c).bind _ = _ at hc
        obtain ⟨j, hj, hj'⟩ := Option.bind_eq_some_iff.1 hc
        exact (Option.some_injective _ hj').symm.trans (lift_eq α hα hj)
      rw [key a i hi, key b i' hi'] at h
      exact lt_asymm hab h

include hα in
/-- Every inert map out of the positions of a tuple has a strongly coCartesian lift: it is over
the identity of the algebra, its target has the modules at the positions that are not forgotten,
and its components are their identities. -/
theorem exists_coCartesian_lift :
    ∃ (Y : ModuleTuple.{u} k) (e : X ⟶ Y),
      Y.alg = X.alg ∧ IsIso e.algHom ∧ ModuleTuple.toFinPtd.IsStronglyCocartesian α e ∧
        ∀ j : Fin Y.index.card, ∃ a, fibre e.indexHom j = {a} ∧ Y.obj j ≍ X.obj a ∧
          ∀ x, (e.maps j).toFun x ≍ (x a).val := by
  refine ⟨pushed α hα, push α hα, rfl, inferInstanceAs (IsIso (𝟙 _)), ?_, fun j =>
    ⟨lift α hα j, ?_, HEq.rfl, fun x => HEq.rfl⟩⟩
  · have hl : ModuleTuple.toFinPtd.IsHomLift α (push α hα) :=
      (inferInstance : ModuleTuple.toFinPtd.IsHomLift (ModuleTuple.toFinPtd.map (push α hα)) (push α hα))
    refine { toIsHomLift := hl, universal_property' := fun {Z} g f hlift => ?_ }
    have hf : f.indexHom = α ≫ g := by
      exact (@IsHomLift.eq_of_isHomLift _ _ _ _ ModuleTuple.toFinPtd X Z (α ≫ g) f hlift).symm
    obtain ⟨h1, h2⟩ := push_pull α hα g f hf
    refine ⟨pull α hα ≫ f, ⟨?_, h2⟩, ?_⟩
    · subst h1
      exact (inferInstance : ModuleTuple.toFinPtd.IsHomLift
        (ModuleTuple.toFinPtd.map (pull α hα ≫ f)) (pull α hα ≫ f))
    · rintro h ⟨-, rfl⟩
      rw [← Category.assoc, pull_push, Category.id_comp]
  · ext a
    rw [mem_fibre, Finset.mem_singleton]
    exact ⟨fun h => (lift_eq α hα h).symm, fun h => h ▸ map_lift α hα j⟩

end Lifts

end DerivedGeometry.OperatorCategorySanity
