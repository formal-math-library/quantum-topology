import Canon.DerivedGeometry.DG.DegreeZeroAlgebra
import Canon.DerivedGeometry.SimplicialModuleFamily
import Canon.Lemmas.DerivedGeometry.SimplicialModules.LevelLift
import Mathlib.CategoryTheory.FiberedCategory.Cocartesian

/-!
# Simplicial module tuples form an opfibration

Along a map of simplicial algebras and a pointed map a simplicial module tuple has a strongly
coCartesian lift: at every level the tensor products of the base changes over the fibres.

## Main definitions and results

* `DerivedGeometry.SimplicialModuleTuple.base k`: the functor to algebras and positions.
* `DerivedGeometry.SimplicialModuleTuple.exists_isStronglyCocartesian`: the lifts.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A morphism lifts a pair of morphisms along a pair of functors when its images do. -/
theorem isHomLift_prod' {E C D : Type*} [Category E] [Category C] [Category D] (F : E ⥤ C)
    (G : E ⥤ D) {a b : E} (ε : a ⟶ b) {c : C} {d : D} (f : F.obj a ⟶ c) (g : G.obj a ⟶ d)
    (hc : F.obj b = c) (hd : G.obj b = d) (hf : F.map ε ≫ eqToHom hc = f)
    (hg : G.map ε ≫ eqToHom hd = g) :
    (F.prod' G).IsHomLift (show (F.prod' G).obj a ⟶ (c, d) from (f, g)) ε := by
  subst hc hd
  obtain rfl : F.map ε = f := (Category.comp_id _).symm.trans hf
  obtain rfl : G.map ε = g := (Category.comp_id _).symm.trans hg
  exact IsHomLift.map (F.prod' G) ε

/-- A morphism that is strongly coCartesian over its image is so over every morphism it lifts. -/
theorem isStronglyCocartesian_of_isHomLift {E C : Type*} [Category E] [Category C] (p : E ⥤ C)
    {a b : E} {c : C} (f : p.obj a ⟶ c) (φ : a ⟶ b) (h : p.IsHomLift f φ)
    (hφ : p.IsStronglyCocartesian (p.map φ) φ) : p.IsStronglyCocartesian f φ := by
  obtain rfl : p.obj b = c := IsHomLift.codomain_eq p f φ
  rwa [IsHomLift.eq_of_isHomLift p f φ]

namespace DegreeZero

/-- A map of algebras in degree zero is a map of dg algebras. -/
def dgHom {R S : CommDGAlgCat.{u} k} (hR : ∀ i ≠ 0, R.obj.deg i = ⊥)
    (hS : ∀ i ≠ 0, S.obj.deg i = ⊥) (hS₀ : ∀ x, x ∈ S.obj.deg 0)
    (f : R.obj.carrier →ₐ[k] S.obj.carrier) : R ⟶ S :=
  ObjectProperty.homMk
    { toAlgHom := f
      map_mem := fun {i x} hx => by
        rcases eq_or_ne i 0 with rfl | hi
        · exact hS₀ _
        · rw [hR i hi, Submodule.mem_bot] at hx
          rw [hx, _root_.map_zero]
          exact zero_mem _
      map_d := fun x => by
        have hd : S.obj.d (f x) = 0 := by
          have h := S.obj.d_mem (hS₀ (f x))
          rwa [hS _ (by norm_num), Submodule.mem_bot] at h
        rw [hd]
        induction x using DirectSum.Decomposition.inductionOn R.obj.deg with
        | zero => simp
        | add a b ha hb =>
          have h₁ := S.obj.d_mem (hS₀ (f a))
          have h₂ := S.obj.d_mem (hS₀ (f b))
          rw [hS _ (by norm_num), Submodule.mem_bot] at h₁ h₂
          rw [map_add, map_add, ha h₁, hb h₂, add_zero]
        | @homogeneous i a =>
          rcases eq_or_ne i 0 with rfl | hi
          · have h := R.obj.d_mem a.2
            rw [hR _ (by norm_num), Submodule.mem_bot] at h
            rw [h, _root_.map_zero]
          · have h : (a : R.obj.carrier) = 0 := (Submodule.mem_bot k).1 (SetLike.le_def.1 (hR i hi).le a.2)
            rw [h, _root_.map_zero, _root_.map_zero] }

/-- Maps of dg algebras are equal when their maps of algebras are. -/
theorem hom_ext {R S : CommDGAlgCat.{u} k} {f g : R ⟶ S}
    (h : f.hom.toAlgHom = g.hom.toAlgHom) : f = g :=
  ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext h)

end DegreeZero

namespace SimplicialModuleTuple

variable (k)

/-- The functor to simplicial algebras and positions. -/
noncomputable abbrev base :
    SimplicialModuleTuple k ⥤ SimplicialObject (CommAlgCat.{u} k) × FinPtd.{u + 1} :=
  (toSimplicialAlgebra k).prod' (toPositions k)

variable {k} (X : SimplicialModuleTuple k)

/-- The positions at level `n` are those at level zero. -/
theorem index_eq (n : SimplexCategoryᵒᵖ) :
    (X.obj.obj n).index = (X.obj.obj (op ⦋0⦌)).index :=
  (X.property.2.1 (SimplexCategory.const n.unop ⦋0⦌ 0).op).choose.symm

/-- The maps of a simplicial module tuple keep every position. -/
theorem indexHom_map {n l : SimplexCategoryᵒᵖ} (f : n ⟶ l) :
    (X.obj.map f).indexHom = eqToHom ((X.index_eq n).trans (X.index_eq l).symm) := by
  obtain ⟨h, hf⟩ := X.property.2.1 f
  exact hf

/-- The maps of positions at all levels of a map of tuples agree. -/
theorem indexHom_app {Y : SimplicialModuleTuple k} (h : X ⟶ Y) (n : SimplexCategoryᵒᵖ) :
    (h.hom.app n).indexHom = eqToHom (X.index_eq n) ≫ (h.hom.app (op ⦋0⦌)).indexHom ≫
      eqToHom (Y.index_eq n).symm := by
  let s : op ⦋0⦌ ⟶ n := (SimplexCategory.const n.unop ⦋0⦌ 0).op
  have e := congrArg ModuleTuple.Hom.indexHom (h.hom.naturality s)
  change (X.obj.map s).indexHom ≫ (h.hom.app n).indexHom =
    (h.hom.app (op ⦋0⦌)).indexHom ≫ (Y.obj.map s).indexHom at e
  rw [X.indexHom_map, Y.indexHom_map, eqToHom_comp_iff] at e
  exact e

/-- The algebras of a simplicial algebra, in degree zero. -/
noncomputable abbrev dgAlgebras (B : SimplicialObject (CommAlgCat.{u} k)) (n : SimplexCategoryᵒᵖ) :
    CommDGAlgCat.{u} k :=
  CommDGAlgCat.ofAlgebra k (B.obj n)

/-- A map of algebras in degree zero out of an algebra of a tuple, as a map of dg algebras. -/
noncomputable abbrev toLevel {B : SimplicialObject (CommAlgCat.{u} k)}
    (φ : (toSimplicialAlgebra k).obj X ⟶ B) (n : SimplexCategoryᵒᵖ) :
    (X.obj.obj n).alg ⟶ dgAlgebras B n :=
  DegreeZero.dgHom (X.property.1 n) (fun _ hi => if_neg hi) CommDGAlgCat.mem_degreeZeroDeg_zero
    (φ.app n).hom

variable {B : SimplicialObject (CommAlgCat.{u} k)} (φ : (toSimplicialAlgebra k).obj X ⟶ B)
  {m : FinPtd.{u}} (α : (X.obj.obj (op ⦋0⦌)).index ⟶ m)

/-- A tuple with a map that is the lift at every level. -/
theorem exists_levelwise_lift :
    ∃ (Y : SimplicialModuleTuple k) (_ : (toSimplicialAlgebra k).obj Y = B)
      (_ : (Y.obj.obj (op ⦋0⦌)).index = m) (ε : X ⟶ Y),
      (base k).IsHomLift (show (base k).obj X ⟶ (B, FinPtd.of.{u + 1} m.card) from (φ, α)) ε ∧
        ∀ n, ModuleTuple.IsLevelLift (ε.hom.app n) := by
  choose N ε hεA hεI hε using fun n => ModuleTuple.exists_levelLift (X.obj.obj n)
    (X.property.2.2 n) (X.toLevel φ n) (eqToHom (X.index_eq n) ≫ α)
  have key : ∀ {n l : SimplexCategoryᵒᵖ} (f : n ⟶ l),
      ∃! χ : (⟨dgAlgebras B n, m, fun j => (N n j).toDGModule⟩ : ModuleTuple k) ⟶
          ⟨dgAlgebras B l, m, fun j => (N l j).toDGModule⟩,
        χ.algHom = DegreeZero.dgHom (fun _ hi => if_neg hi) (fun _ hi => if_neg hi)
            CommDGAlgCat.mem_degreeZeroDeg_zero (B.map f).hom ∧ χ.indexHom = 𝟙 m ∧
          ε n ≫ χ = X.obj.map f ≫ ε l := fun {n l} f => by
    refine hε n ⟨dgAlgebras B l, m, fun j => (N l j).toDGModule⟩
      (DegreeZero.dgHom (fun _ hi => if_neg hi) (fun _ hi => if_neg hi)
        CommDGAlgCat.mem_degreeZeroDeg_zero (B.map f).hom) (𝟙 m) (X.obj.map f ≫ ε l) ?_ ?_
    · change (X.obj.map f).algHom ≫ (ε l).algHom = (ε n).algHom ≫ _
      rw [hεA, hεA]
      exact DegreeZero.hom_ext (congrArg CommAlgCat.Hom.hom (φ.naturality f))
    · change (X.obj.map f).indexHom ≫ (ε l).indexHom = (ε n).indexHom ≫ 𝟙 m
      rw [hεI, hεI, Category.comp_id, X.indexHom_map, eqToHom_trans_assoc]
  choose μ hμ huniq using @key
  let Y : SimplicialObject (ModuleTuple.{u} k) :=
    { obj := fun n => ⟨dgAlgebras B n, m, fun j => (N n j).toDGModule⟩
      map := fun f => μ f
      map_id := fun n => (huniq _ _ ⟨DegreeZero.hom_ext (congrArg CommAlgCat.Hom.hom
        (B.map_id n)).symm, rfl, by rw [X.obj.map_id, Category.id_comp, Category.comp_id]⟩).symm
      map_comp := fun f g => (huniq _ _ ⟨by
        change (μ f).algHom ≫ (μ g).algHom = _
        rw [(hμ f).1, (hμ g).1]
        exact DegreeZero.hom_ext (congrArg CommAlgCat.Hom.hom (B.map_comp f g)).symm, by
        change (μ f).indexHom ≫ (μ g).indexHom = _
        rw [(hμ f).2.1, (hμ g).2.1, Category.comp_id], by
        rw [← Category.assoc, (hμ f).2.2, Category.assoc, (hμ g).2.2, ← Category.assoc,
          ← X.obj.map_comp]⟩).symm }
  let Y' : SimplicialModuleTuple k := ⟨Y, fun _ _ hi => if_neg hi,
    fun f => ⟨rfl, (hμ f).2.1⟩, fun n j => ⟨N n j, rfl⟩⟩
  let ε' : X ⟶ Y' := ObjectProperty.homMk
    { app := ε, naturality := fun n l f => (hμ f).2.2.symm }
  have hB : (toSimplicialAlgebra k).obj Y' = B :=
    CategoryTheory.Functor.ext (fun _ => rfl) fun n l f => by
      refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
      exact CommAlgCat.hom_ext (congrArg (fun ψ => ψ.hom.toAlgHom) (hμ f).1)
  refine ⟨Y', hB, rfl, ε', isHomLift_prod' (toSimplicialAlgebra k) (toPositions k) ε' φ _ hB rfl
    (NatTrans.ext (funext fun n => ?_)) ?_, hε⟩
  · refine (NatTrans.comp_app _ _ n).trans ?_
    rw [eqToHom_app]
    refine (Category.comp_id _).trans ?_
    exact CommAlgCat.hom_ext (congrArg (fun ψ => ψ.hom.toAlgHom) (hεA n))
  · refine (Category.comp_id _).trans ?_
    exact (hεI (op ⦋0⦌)).trans (Category.id_comp α)

/-- A map that is a lift at every level is strongly coCartesian. -/
theorem isStronglyCocartesian_of_levelwise {X Y : SimplicialModuleTuple k} (ε : X ⟶ Y)
    (hε : ∀ n, ModuleTuple.IsLevelLift (ε.hom.app n)) :
    (base k).IsStronglyCocartesian ((base k).map ε) ε := by
  refine { toIsHomLift := IsHomLift.map (base k) ε, universal_property' := fun {Z} g h hh => ?_ }
  have e : (base k).map ε ≫ g = (base k).map h :=
    IsHomLift.eq_of_isHomLift (base k) ((base k).map ε ≫ g) h
  let ψ : ∀ n, (Y.obj.obj n).alg ⟶ (Z.obj.obj n).alg := fun n =>
    DegreeZero.dgHom (Y.property.1 n) (Z.property.1 n) (Z.mem_deg_zero n) (g.1.app n).hom
  let β₀ : (Y.obj.obj (op ⦋0⦌)).index ⟶ (Z.obj.obj (op ⦋0⦌)).index := g.2
  let β : ∀ n, (Y.obj.obj n).index ⟶ (Z.obj.obj n).index := fun n =>
    eqToHom (Y.index_eq n) ≫ β₀ ≫ eqToHom (Z.index_eq n).symm
  have key : ∀ n, ∃! χ : Y.obj.obj n ⟶ Z.obj.obj n,
      χ.algHom = ψ n ∧ χ.indexHom = β n ∧ ε.hom.app n ≫ χ = h.hom.app n := fun n => by
    refine hε n _ (ψ n) (β n) _ (DegreeZero.hom_ext ?_) ?_
    · exact congrArg (fun a : (toSimplicialAlgebra k).obj X ⟶ (toSimplicialAlgebra k).obj Z =>
        (a.app n).hom) (congrArg Prod.fst e).symm
    · have e₀ : (ε.hom.app (op ⦋0⦌)).indexHom ≫ β₀ = (h.hom.app (op ⦋0⦌)).indexHom :=
        congrArg Prod.snd e
      rw [X.indexHom_app ε, X.indexHom_app h, ← e₀]
      simp [β]
  choose χ hχ huniq using key
  have nat : ∀ ⦃n l : SimplexCategoryᵒᵖ⦄ (f : n ⟶ l),
      Y.obj.map f ≫ χ l = χ n ≫ Z.obj.map f := fun n l f => by
    refine (hε n _ ((χ n).algHom ≫ (Z.obj.map f).algHom) ((χ n).indexHom ≫ (Z.obj.map f).indexHom)
      (h.hom.app n ≫ Z.obj.map f) ?_ ?_).unique ⟨?_, ?_, ?_⟩ ⟨rfl, rfl, ?_⟩
    · change (h.hom.app n).algHom ≫ _ = _
      rw [← (hχ n).2.2]
      exact Category.assoc _ _ _
    · change (h.hom.app n).indexHom ≫ _ = _
      rw [← (hχ n).2.2]
      exact Category.assoc _ _ _
    · change (Y.obj.map f).algHom ≫ (χ l).algHom = _
      rw [(hχ l).1, (hχ n).1]
      exact DegreeZero.hom_ext (congrArg CommAlgCat.Hom.hom (g.1.naturality f))
    · change (Y.obj.map f).indexHom ≫ (χ l).indexHom = _
      rw [(hχ l).2.1, (hχ n).2.1, Y.indexHom_map, Z.indexHom_map]
      simp [β]
    · rw [← Category.assoc, ← ε.hom.naturality f, Category.assoc, (hχ l).2.2, h.hom.naturality f]
    · rw [← Category.assoc, (hχ n).2.2]
  let χ' : Y ⟶ Z := ObjectProperty.homMk { app := χ, naturality := nat }
  have hχ₀ : (χ (op ⦋0⦌)).indexHom = β₀ := by simp [(hχ (op ⦋0⦌)).2.1, β]
  have hbase : (base k).map χ' = g :=
    Prod.ext (NatTrans.ext (funext fun n => CommAlgCat.hom_ext
      (congrArg (fun a => a.hom.toAlgHom) (hχ n).1))) hχ₀
  refine ⟨χ', ⟨hbase ▸ IsHomLift.map (base k) χ', ?_⟩, fun χ₂ ⟨h₂, h₂'⟩ => ?_⟩
  · exact ObjectProperty.hom_ext _ (NatTrans.ext (funext fun n => (hχ n).2.2))
  · have e₂ : g = (base k).map χ₂ := IsHomLift.eq_of_isHomLift (base k) g χ₂
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun n => huniq n _ ⟨?_, ?_, ?_⟩))
    · exact DegreeZero.hom_ext (congrArg
        (fun a : (base k).obj Y ⟶ (base k).obj Z => (a.1.app n).hom) e₂.symm)
    · rw [Y.indexHom_app χ₂]
      have e₃ : (χ₂.hom.app (op ⦋0⦌)).indexHom = β₀ :=
        congrArg (fun a : (base k).obj Y ⟶ (base k).obj Z => a.2) e₂.symm
      rw [e₃]
    · exact congrArg (fun a : X ⟶ Z => a.hom.app n) h₂'

/-- **The simplicial module tuples have strongly coCartesian lifts.** -/
theorem exists_isStronglyCocartesian (X : SimplicialModuleTuple k)
    {i : SimplicialObject (CommAlgCat.{u} k) × FinPtd.{u + 1}} (f : (base k).obj X ⟶ i) :
    ∃ (Y : SimplicialModuleTuple k) (ε : X ⟶ Y), (base k).IsStronglyCocartesian f ε := by
  obtain ⟨B, n⟩ := i
  obtain ⟨Y, -, -, ε, hlift, hε⟩ :=
    X.exists_levelwise_lift f.1 (show (X.obj.obj (op ⦋0⦌)).index ⟶ FinPtd.of n.card from f.2)
  exact ⟨Y, ε, isStronglyCocartesian_of_isHomLift (base k) f ε hlift
    (isStronglyCocartesian_of_levelwise ε hε)⟩

end SimplicialModuleTuple

end DerivedGeometry
