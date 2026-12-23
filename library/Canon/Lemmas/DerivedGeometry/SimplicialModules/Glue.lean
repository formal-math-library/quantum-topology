import Canon.Lemmas.DerivedGeometry.SimplicialModules.TupleMembers

/-!
# Simplicial module tuples from their members

A finite family of simplicial module tuples with one position over one simplicial algebra is, up
to isomorphism over the base, the family of the members of one tuple.

## Main results

* `DerivedGeometry.SimplicialModuleTuple.exists_tuple_of_members`.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A tuple of semifree modules with one position has lifts with one semifree module. -/
theorem ModuleTuple.exists_levelLift_single (X : ModuleTuple.{u} k)
    (hX : ∀ a, ∃ P : SemifreeModule X.alg.obj, X.obj a = P.toDGModule) {B : CommDGAlgCat.{u} k}
    (φ : X.alg ⟶ B) (α : X.index ⟶ FinPtd.of 1) :
    ∃ (P : SemifreeModule B.obj) (ε : X ⟶ ⟨B, FinPtd.of 1, fun _ => P.toDGModule⟩),
      ε.algHom = φ ∧ ε.indexHom = α ∧ IsLevelLift ε := by
  obtain ⟨N, ε, h⟩ := exists_levelLift X hX φ α
  have hN : N = fun _ => N 0 := funext fun j => congrArg N (Fin.fin_one_eq_zero j)
  revert ε h
  rw [hN]
  exact fun ε h => ⟨N 0, ε, h⟩

namespace SimplicialModuleTuple

/-- The components of a morphism of a product given by an equality. -/
theorem prod_eqToHom {C D : Type*} [Category C] [Category D] {a b : C × D} (h : a = b) :
    (eqToHom h).1 = eqToHom (congrArg Prod.fst h) ∧
      (eqToHom h).2 = eqToHom (congrArg Prod.snd h) := by
  subst h
  exact ⟨rfl, rfl⟩

/-- A family of tuples with one position over one algebra is that of the members of a tuple. -/
theorem exists_tuple_of_members (A : SimplicialObject (CommAlgCat.{u} k)) (n : ℕ)
    (Y : Fin n → SimplicialModuleTuple k)
    (hY : ∀ i, (base k).obj (Y i) = (A, FinPtd.of 1)) :
    ∃ (X : SimplicialModuleTuple k) (h : (X.obj.obj (op ⦋0⦌)).index.card = n)
      (_ : (base k).obj X = (A, FinPtd.of n)),
      ∀ i : Fin n, ∃ e : Y i ≅ X.member (Fin.cast h.symm i),
        (base k).IsHomLift (𝟙 ((base k).obj (Y i))) e.hom := by
  have hA : ∀ i, (toSimplicialAlgebra k).obj (Y i) = A := fun i => congrArg Prod.fst (hY i)
  have hI : ∀ i m, ((Y i).obj.obj m).index = FinPtd.of.{u} 1 := fun i m =>
    ((Y i).index_eq m).trans (ULift.ext _ _ (congrArg (fun z : _ × FinPtd.{u + 1} => z.2.card)
      (hY i) :))
  choose P ε hεA hεI hε using fun i m => ModuleTuple.exists_levelLift_single ((Y i).obj.obj m)
    ((Y i).property.2.2 m) ((Y i).toLevel (eqToHom (hA i)) m) (eqToHom (hI i m))
  have key : ∀ i {m l : SimplexCategoryᵒᵖ} (f : m ⟶ l),
      ∃! χ : (⟨dgAlgebras A m, FinPtd.of 1, fun _ => (P i m).toDGModule⟩ : ModuleTuple k) ⟶
          ⟨dgAlgebras A l, FinPtd.of 1, fun _ => (P i l).toDGModule⟩,
        χ.algHom = DegreeZero.dgHom (fun _ hi => if_neg hi) (fun _ hi => if_neg hi)
            CommDGAlgCat.mem_degreeZeroDeg_zero (A.map f).hom ∧ χ.indexHom = 𝟙 _ ∧
          ε i m ≫ χ = (Y i).obj.map f ≫ ε i l := fun i {m l} f => by
    refine hε i m ⟨dgAlgebras A l, FinPtd.of 1, fun _ => (P i l).toDGModule⟩
      (DegreeZero.dgHom (fun _ hi => if_neg hi) (fun _ hi => if_neg hi)
        CommDGAlgCat.mem_degreeZeroDeg_zero (A.map f).hom) (𝟙 _) ((Y i).obj.map f ≫ ε i l) ?_ ?_
    · change ((Y i).obj.map f).algHom ≫ (ε i l).algHom = (ε i m).algHom ≫ _
      rw [hεA, hεA]
      exact DegreeZero.hom_ext (congrArg CommAlgCat.Hom.hom ((eqToHom (hA i)).naturality f))
    · change ((Y i).obj.map f).indexHom ≫ (ε i l).indexHom = (ε i m).indexHom ≫ 𝟙 _
      rw [hεI, hεI, Category.comp_id, (Y i).indexHom_map, eqToHom_trans]
  choose χ hχ hχuniq using @key
  let T : SimplexCategoryᵒᵖ → ModuleTuple.{u} k := fun m =>
    ⟨dgAlgebras A m, FinPtd.of n, fun i => (P i m).toDGModule⟩
  have key' : ∀ {m l : SimplexCategoryᵒᵖ} (f : m ⟶ l), ∃! μ : T m ⟶ T l,
      μ.algHom = DegreeZero.dgHom (fun _ hi => if_neg hi) (fun _ hi => if_neg hi)
            CommDGAlgCat.mem_degreeZeroDeg_zero (A.map f).hom ∧ μ.indexHom = 𝟙 _ ∧
        ∀ i, μ ≫ (T l).projHom i = (T m).projHom i ≫ χ i f := fun {m l} f =>
    ModuleTuple.existsUnique_comp_projHom (Z := T m) (X := T l) _ (𝟙 _)
      (fun i => (T m).projHom i ≫ χ i f)
      (fun i => (Category.id_comp _).trans (hχ i f).1)
      (fun i => ((congrArg (FinPtd.rho.{u} n i ≫ ·) (hχ i f).2.1).trans
        (Category.comp_id _)).trans (Category.id_comp _).symm)
  choose μ hμ hμuniq using @key'
  have hχid : ∀ i m, χ i (𝟙 m) = 𝟙 _ := fun i m =>
    (hχuniq i _ _ ⟨DegreeZero.hom_ext (congrArg CommAlgCat.Hom.hom (A.map_id m)).symm, rfl,
      by rw [(Y i).obj.map_id, Category.id_comp, Category.comp_id]⟩).symm
  have hχcomp : ∀ i {a b c : SimplexCategoryᵒᵖ} (f : a ⟶ b) (g : b ⟶ c),
      χ i (f ≫ g) = χ i f ≫ χ i g := fun i {a b c} f g =>
    (hχuniq i _ _ ⟨by
      change (χ i f).algHom ≫ (χ i g).algHom = _
      rw [(hχ i f).1, (hχ i g).1]
      exact DegreeZero.hom_ext (congrArg CommAlgCat.Hom.hom (A.map_comp f g)).symm, by
      change (χ i f).indexHom ≫ (χ i g).indexHom = _
      rw [(hχ i f).2.1, (hχ i g).2.1, Category.comp_id], by
      rw [← Category.assoc, (hχ i f).2.2, Category.assoc, (hχ i g).2.2, ← Category.assoc,
        ← (Y i).obj.map_comp]⟩).symm
  let Z : SimplicialObject (ModuleTuple.{u} k) :=
    { obj := T
      map := fun f => μ f
      map_id := fun m => (hμuniq (𝟙 m) _ ⟨DegreeZero.hom_ext (congrArg CommAlgCat.Hom.hom
        (A.map_id m)).symm, rfl, fun i => by
          rw [Category.id_comp, hχid, Category.comp_id]⟩).symm
      map_comp := fun {a b c} f g => (hμuniq (f ≫ g) _ ⟨by
        change (μ f).algHom ≫ (μ g).algHom = _
        rw [(hμ f).1, (hμ g).1]
        exact DegreeZero.hom_ext (congrArg CommAlgCat.Hom.hom (A.map_comp f g)).symm, by
        change (μ f).indexHom ≫ (μ g).indexHom = _
        rw [(hμ f).2.1, (hμ g).2.1, Category.comp_id], fun i => by
        rw [Category.assoc, (hμ g).2.2, ← Category.assoc, (hμ f).2.2, Category.assoc,
          ← hχcomp]⟩).symm }
  let X : SimplicialModuleTuple k := ⟨Z, fun _ _ hi => if_neg hi,
    fun f => ⟨rfl, (hμ f).2.1⟩, fun m i => ⟨P i m, rfl⟩⟩
  have hX : (toSimplicialAlgebra k).obj X = A :=
    CategoryTheory.Functor.ext (fun _ => rfl) fun m l f => by
      refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
      exact CommAlgCat.hom_ext (congrArg (fun ψ => ψ.hom.toAlgHom) (hμ f).1)
  refine ⟨X, rfl, Prod.ext hX rfl, fun i => ?_⟩
  have hmember : ∀ {m l : SimplexCategoryᵒᵖ} (f : m ⟶ l), X.memberMap i f = χ i f := fun f =>
    X.memberMap_eq i f ((hχ i f).1.trans (hμ f).1.symm) (hχ i f).2.1 ((hμ f).2.2 i).symm
  let e : Y i ⟶ X.member (Fin.cast rfl i) := ObjectProperty.homMk
    { app := fun m => ε i m
      naturality := fun m l f => by
        refine Eq.trans ?_ (congrArg (ε i m ≫ ·) (hmember f)).symm
        exact (hχ i f).2.2.symm }
  have hm : (toSimplicialAlgebra k).obj (X.member (Fin.cast rfl i)) = A :=
    CategoryTheory.Functor.ext (fun _ => rfl) fun m l f => by
      refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
      exact CommAlgCat.hom_ext (congrArg (fun ψ => ψ.hom.toAlgHom)
        ((X.memberMap_spec i f).1.trans (hμ f).1))
  have hm' : (base k).obj (X.member (Fin.cast rfl i)) = (A, FinPtd.of 1) := Prod.ext hm rfl
  have hbase : (base k).map e = eqToHom ((hY i).trans hm'.symm) := by
    refine Prod.ext (NatTrans.ext (funext fun m => ?_)) ?_
    · refine CommAlgCat.hom_ext ((congrArg (fun t => t.hom.toAlgHom) (hεA i m)).trans ?_)
      rw [(prod_eqToHom ((hY i).trans hm'.symm)).1, eqToHom_app]
      change ((eqToHom (hA i)).app m).hom = _
      rw [eqToHom_app]
      rfl
    · rw [(prod_eqToHom ((hY i).trans hm'.symm)).2]
      exact hεI i (op ⦋0⦌)
  have hs : (base k).IsStronglyCocartesian ((base k).map e) e :=
    isStronglyCocartesian_of_levelwise e fun m => hε i m
  have : IsIso ((base k).map e) := by rw [hbase]; infer_instance
  have : IsIso e := Functor.IsStronglyCocartesian.isIso_of_base_isIso (base k) ((base k).map e) e
  refine ⟨asIso e, IsHomLift.of_fac' (base k) _ e rfl (hm'.trans (hY i).symm) ?_⟩
  rw [hbase]
  exact ((congrArg (eqToHom _ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)).symm

end SimplicialModuleTuple

end DerivedGeometry
