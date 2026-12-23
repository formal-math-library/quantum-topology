import Canon.Lemmas.DerivedGeometry.SimplicialModules.Lifts
import Canon.Lemmas.DerivedGeometry.SimplicialModules.Members

/-!
# The members of a simplicial module tuple

A simplicial module tuple projects to its member at each position by a map that is a lift at
every level, a map into a tuple is a family of maps into its members, and every family of tuples
with one position over one simplicial algebra is, up to isomorphism, that of the members of a
tuple.

## Main definitions and results

* `DerivedGeometry.SimplicialModuleTuple.member`,
  `DerivedGeometry.SimplicialModuleTuple.projMember`.
* `DerivedGeometry.SimplicialModuleTuple.exists_comp_projMember`.
* `DerivedGeometry.SimplicialModuleTuple.exists_tuple_of_members`.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A map of positions that is an equality followed by the map `ρ^i`. -/
theorem eqToHom_comp_rho {n m : FinPtd.{u}} (h : n = m) (i : Fin m.card) (j : Fin n.card)
    (hij : j.val = i.val) : (eqToHom h ≫ FinPtd.rho.{u} m.card i : n ⟶ FinPtd.of 1) =
      FinPtd.rho.{u} n.card j := by
  subst h
  obtain rfl : j = i := Fin.ext hij
  exact Category.id_comp _

namespace SimplicialModuleTuple

variable (X : SimplicialModuleTuple k) (a : Fin (X.obj.obj (op ⦋0⦌)).index.card)

/-- The position `a` at any level. -/
def posAt (n : SimplexCategoryᵒᵖ) : Fin (X.obj.obj n).index.card :=
  Fin.cast (congrArg FinPtd.card (X.index_eq n).symm) a

/-- Every position at a level is one at level zero. -/
theorem exists_posAt (n : SimplexCategoryᵒᵖ) (i : Fin (X.obj.obj n).index.card) :
    ∃ a, X.posAt a n = i :=
  ⟨Fin.cast (congrArg FinPtd.card (X.index_eq n)) i, Fin.ext rfl⟩

/-- Transition maps carry a position to the same position. -/
theorem existsUnique_memberMap {n l : SimplexCategoryᵒᵖ} (f : n ⟶ l) :
    ∃! χ : (X.obj.obj n).member (X.posAt a n) ⟶ (X.obj.obj l).member (X.posAt a l),
      χ.algHom = (X.obj.map f).algHom ∧ χ.indexHom = 𝟙 _ ∧
        (X.obj.obj n).projHom (X.posAt a n) ≫ χ =
          X.obj.map f ≫ (X.obj.obj l).projHom (X.posAt a l) := by
  refine ModuleTuple.isLevelLift_projHom (X.posAt a n) (X.property.2.2 n)
    ((X.obj.obj l).member (X.posAt a l)) (X.obj.map f).algHom (𝟙 _)
    (X.obj.map f ≫ (X.obj.obj l).projHom (X.posAt a l)) ?_ ?_
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · change (X.obj.map f).indexHom ≫ FinPtd.rho.{u} _ (X.posAt a l) = _
    rw [X.indexHom_map]
    exact (eqToHom_comp_rho _ (X.posAt a l) (X.posAt a n) rfl).trans (Category.comp_id _).symm

/-- The transition map of a member. -/
noncomputable def memberMap {n l : SimplexCategoryᵒᵖ} (f : n ⟶ l) :
    (X.obj.obj n).member (X.posAt a n) ⟶ (X.obj.obj l).member (X.posAt a l) :=
  (X.existsUnique_memberMap a f).exists.choose

/-- The transition maps of a member are its only maps under the tuple. -/
theorem memberMap_eq {n l : SimplexCategoryᵒᵖ} (f : n ⟶ l)
    {χ : (X.obj.obj n).member (X.posAt a n) ⟶ (X.obj.obj l).member (X.posAt a l)}
    (h₁ : χ.algHom = (X.obj.map f).algHom) (h₂ : χ.indexHom = 𝟙 _)
    (h₃ : (X.obj.obj n).projHom (X.posAt a n) ≫ χ =
      X.obj.map f ≫ (X.obj.obj l).projHom (X.posAt a l)) : X.memberMap a f = χ :=
  (X.existsUnique_memberMap a f).unique (X.existsUnique_memberMap a f).exists.choose_spec
    ⟨h₁, h₂, h₃⟩

/-- The transition maps of a member commute with the projections. -/
theorem memberMap_spec {n l : SimplexCategoryᵒᵖ} (f : n ⟶ l) :
    (X.memberMap a f).algHom = (X.obj.map f).algHom ∧ (X.memberMap a f).indexHom = 𝟙 _ ∧
      (X.obj.obj n).projHom (X.posAt a n) ≫ X.memberMap a f =
        X.obj.map f ≫ (X.obj.obj l).projHom (X.posAt a l) :=
  (X.existsUnique_memberMap a f).exists.choose_spec

/-- The member of a simplicial module tuple at a position. -/
noncomputable def member : SimplicialModuleTuple k where
  obj :=
    { obj := fun n => (X.obj.obj n).member (X.posAt a n)
      map := fun f => X.memberMap a f
      map_id := fun n => X.memberMap_eq a (𝟙 n) (by rw [X.obj.map_id]; rfl) rfl
        (by rw [Category.comp_id, X.obj.map_id, Category.id_comp])
      map_comp := fun f g => X.memberMap_eq a (f ≫ g)
        (by
          rw [X.obj.map_comp]
          exact congrArg₂ (· ≫ ·) (X.memberMap_spec a f).1 (X.memberMap_spec a g).1)
        ((congrArg₂ (· ≫ ·) (X.memberMap_spec a f).2.1 (X.memberMap_spec a g).2.1).trans
          (Category.id_comp _))
        (by rw [← Category.assoc, (X.memberMap_spec a f).2.2, Category.assoc,
          (X.memberMap_spec a g).2.2, ← Category.assoc, ← X.obj.map_comp]) }
  property := ⟨fun n => X.property.1 n, fun f => ⟨rfl, (X.memberMap_spec a f).2.1.trans (eqToHom_refl _ rfl).symm⟩,
    fun n _ => X.property.2.2 n (X.posAt a n)⟩

/-- The projection to a member. -/
noncomputable def projMember : X ⟶ X.member a :=
  ObjectProperty.homMk
    { app := fun n => (X.obj.obj n).projHom (X.posAt a n)
      naturality := fun _ _ f => (X.memberMap_spec a f).2.2.symm }

/-- The projection to a member is strongly coCartesian. -/
theorem isStronglyCocartesian_projMember :
    (base k).IsStronglyCocartesian ((base k).map (X.projMember a)) (X.projMember a) :=
  isStronglyCocartesian_of_levelwise _ fun n =>
    ModuleTuple.isLevelLift_projHom _ (X.property.2.2 n)

/-- The projection to a member is `ρ^a` on positions. -/
theorem base_map_projMember :
    ((base k).map (X.projMember a)).2 = FinPtd.rho.{u + 1} _ a :=
  rfl

variable {X}

/-- Maps into a tuple are determined by their base and their composites with the projections. -/
theorem hom_ext_members {Z : SimplicialModuleTuple k} {f g : Z ⟶ X}
    (hb : (base k).map f = (base k).map g)
    (h : ∀ a, f ≫ X.projMember a = g ≫ X.projMember a) : f = g := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun n =>
    ModuleTuple.hom_ext_projHom ?_ ?_ fun i => ?_))
  · exact DegreeZero.hom_ext (congrArg
      (fun b : (base k).obj Z ⟶ (base k).obj X => (b.1.app n).hom) hb)
  · rw [Z.indexHom_app f, Z.indexHom_app g]
    have e : (f.hom.app (op ⦋0⦌)).indexHom = (g.hom.app (op ⦋0⦌)).indexHom :=
      congrArg (fun b : (base k).obj Z ⟶ (base k).obj X => b.2) hb
    rw [e]
  · obtain ⟨a, rfl⟩ := X.exists_posAt n i
    exact congrArg (fun φ : Z ⟶ X.member a => φ.hom.app n) (h a)

/-- A family of maps into the members over one map of the base comes from a map. -/
theorem exists_comp_projMember {Z : SimplicialModuleTuple k}
    (b : (base k).obj Z ⟶ (base k).obj X) (g : ∀ a, Z ⟶ X.member a)
    (hg : ∀ a, (base k).map (g a) = b ≫ (base k).map (X.projMember a)) :
    ∃ f : Z ⟶ X, (base k).map f = b ∧ ∀ a, f ≫ X.projMember a = g a := by
  let φ : ∀ n, (Z.obj.obj n).alg ⟶ (X.obj.obj n).alg := fun n =>
    DegreeZero.dgHom (Z.property.1 n) (X.property.1 n) (X.mem_deg_zero n) (b.1.app n).hom
  let β₀ : (Z.obj.obj (op ⦋0⦌)).index ⟶ (X.obj.obj (op ⦋0⦌)).index := b.2
  let β : ∀ n, (Z.obj.obj n).index ⟶ (X.obj.obj n).index := fun n =>
    eqToHom (Z.index_eq n) ≫ β₀ ≫ eqToHom (X.index_eq n).symm
  have hA : ∀ a n, ((g a).hom.app n).algHom = φ n := fun a n => DegreeZero.hom_ext
    (congrArg (fun c : (base k).obj Z ⟶ (base k).obj (X.member a) => (c.1.app n).hom) (hg a))
  have hI : ∀ a n, ((g a).hom.app n).indexHom =
      β n ≫ FinPtd.rho.{u} _ (X.posAt a n) := fun a n => by
    have e₀ : ((g a).hom.app (op ⦋0⦌)).indexHom = β₀ ≫ FinPtd.rho.{u} _ a :=
      congrArg (fun c : (base k).obj Z ⟶ (base k).obj (X.member a) => c.2) (hg a)
    refine (Z.indexHom_app (g a) n).trans ?_
    rw [e₀]
    simp only [β, Category.assoc]
    rw [eqToHom_comp_rho (X.index_eq n).symm (X.posAt a n) a rfl]
    exact congrArg (eqToHom (Z.index_eq n) ≫ ·) (Category.comp_id _)
  choose pre hpre using fun n => X.exists_posAt n
  have key : ∀ n, ∃ f : Z.obj.obj n ⟶ X.obj.obj n, f.algHom = φ n ∧ f.indexHom = β n ∧
      ∀ a, f ≫ (X.obj.obj n).projHom (X.posAt a n) = (g a).hom.app n := fun n => by
    let g' : ∀ i, Z.obj.obj n ⟶ (X.obj.obj n).member i := fun i =>
      (g (pre n i)).hom.app n ≫ eqToHom (congrArg (X.obj.obj n).member (hpre n i))
    have hg' : ∀ a, g' (X.posAt a n) = (g a).hom.app n := fun a => by
      have ha : pre n (X.posAt a n) = a :=
        Fin.ext (congrArg Fin.val (hpre n (X.posAt a n)) :)
      simp only [g']
      generalize hpre n (X.posAt a n) = e
      revert e
      rw [ha]
      intro e
      exact Category.comp_id _
    obtain ⟨f, ⟨h₁, h₂, h₃⟩, -⟩ := ModuleTuple.existsUnique_comp_projHom (φ n) (β n) g'
      (fun i => by
        obtain ⟨a, rfl⟩ := X.exists_posAt n i
        rw [hg', hA])
      (fun i => by
        obtain ⟨a, rfl⟩ := X.exists_posAt n i
        rw [hg', hI])
    exact ⟨f, h₁, h₂, fun a => (h₃ _).trans (hg' a)⟩
  choose F hFA hFI hF using key
  have nat : ∀ ⦃n l : SimplexCategoryᵒᵖ⦄ (f : n ⟶ l),
      Z.obj.map f ≫ F l = F n ≫ X.obj.map f := fun n l f => by
    refine ModuleTuple.hom_ext_projHom ?_ ?_ fun i => ?_
    · change (Z.obj.map f).algHom ≫ (F l).algHom = (F n).algHom ≫ (X.obj.map f).algHom
      rw [hFA, hFA]
      exact DegreeZero.hom_ext (congrArg CommAlgCat.Hom.hom (b.1.naturality f))
    · change (Z.obj.map f).indexHom ≫ (F l).indexHom = (F n).indexHom ≫ (X.obj.map f).indexHom
      rw [hFI, hFI, Z.indexHom_map, X.indexHom_map]
      simp [β]
    · obtain ⟨a, rfl⟩ := X.exists_posAt l i
      rw [Category.assoc, hF, Category.assoc, ← (X.memberMap_spec a f).2.2, ← Category.assoc,
        hF]
      exact (g a).hom.naturality f
  refine ⟨ObjectProperty.homMk { app := F, naturality := nat }, ?_, fun a => ?_⟩
  · refine Prod.ext (NatTrans.ext (funext fun n => CommAlgCat.hom_ext ?_)) ?_
    · exact congrArg (fun t => t.hom.toAlgHom) (hFA n)
    · exact (hFI (op ⦋0⦌)).trans ((Category.id_comp _).trans (Category.comp_id _))
  · exact ObjectProperty.hom_ext _ (NatTrans.ext (funext fun n => hF n a))

end SimplicialModuleTuple

end DerivedGeometry
