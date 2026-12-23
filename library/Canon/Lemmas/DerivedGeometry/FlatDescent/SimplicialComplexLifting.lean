import Canon.Lemmas.DerivedGeometry.AnimatedDG.SphereFilling
import Canon.Lemmas.DerivedGeometry.DGModule.GroupFibration
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.Tactic.Abel

/-!
# Relative lifting against a quasi-isomorphism of complexes of simplicial abelian groups

A complex of simplicial abelian groups is fillable when all spheres fill in every degree and a
cycle with trivial faces on a horn is the differential of an element with trivial faces there.
For a chain map `Φ : C ⟶ C'` of fillable complexes which induces isomorphisms on the homology of
vertices, a pair `(r, g)` with `d r = 0` and `Φ r = d g` has the form `(d f, Φ f - d u)`, and
`f`, `u` can be prescribed on any simplicial subset of the parameters.

## Main definitions and results

* `DerivedGeometry.IsFillable C`, `DerivedGeometry.IsQuasiIsoAtVertices Φ`;
* `DerivedGeometry.IsFillable.fibration_d`: the differential is a Kan fibration onto cycles;
* `DerivedGeometry.exists_relative_primitive`: the lifting.
-/

universe u

open CategoryTheory Simplicial SSet HomotopicalAlgebra MorphismProperty Opposite
open SSet.modelCategoryQuillen

namespace DerivedGeometry

/-- The underlying simplicial set of a simplicial abelian group. -/
abbrev setOf (A : SimplexCategoryᵒᵖ ⥤ AddCommGrpCat.{u}) : SSet.{u} :=
  A ⋙ forget AddCommGrpCat.{u}

section Hom

variable {A B : SimplicialObject AddCommGrpCat.{u}}

/-- The faces of a map from the boundary of a simplex form a sphere. -/
theorem isSphere_of_boundary : ∀ {n : ℕ}
    (t : (∂Δ[n + 1] : SSet.{u}) ⟶ setOf A),
    IsSphere (A := A) fun j => yonedaEquiv (boundary.ι j ≫ t)
  | 0, _ => trivial
  | m + 1, t => fun i j hij => by
    have key : stdSimplex.δ i ≫ boundary.ι.{u} j.succ = stdSimplex.δ j ≫ boundary.ι i.castSucc := by
      rw [← cancel_mono (∂Δ[m + 2].ι), Category.assoc, Category.assoc, boundary.ι_ι,
        boundary.ι_ι]
      exact stdSimplex.δ_comp_δ hij
    exact ((stdSimplex.yonedaEquiv_δ_comp (boundary.ι j.succ ≫ t) i).symm.trans
      ((congrArg yonedaEquiv (by rw [← Category.assoc, key, Category.assoc])).trans
        (stdSimplex.yonedaEquiv_δ_comp (boundary.ι i.castSucc ≫ t) j)) :)

/-- A homomorphism whose source fills spheres, which is surjective on vertices and lifts
simplices without faces to simplices without faces, has the right lifting property against
monomorphisms. -/
theorem rlp_monomorphisms_addCommGrp (p : A ⟶ B)
    (hA : ∀ (n : ℕ) (x : Fin (n + 2) → A _⦋n⦌), IsSphere x → ∃ y, ∀ j, A.δ j y = x j)
    (h₀ : ∀ b : B _⦋0⦌, ∃ a, p.app _ a = b)
    (h : ∀ (n : ℕ) (b : B _⦋n + 1⦌), (∀ j, B.δ j b = 0) →
      ∃ a : A _⦋n + 1⦌, (∀ j, A.δ j a = 0) ∧ p.app _ a = b) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (Functor.whiskerRight p (forget AddCommGrpCat.{u}) : setOf A ⟶ setOf B) := by
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {t b} sq => ?_⟩
  obtain _ | n := n
  · obtain ⟨a, ha⟩ := h₀ (yonedaEquiv b)
    refine ⟨⟨⟨yonedaEquiv.symm a, boundary.hom_ext₀, yonedaEquiv.injective ?_⟩⟩⟩
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact ha
  · obtain ⟨a₀, ha₀⟩ := hA n _ (isSphere_of_boundary t)
    let y : B _⦋n + 1⦌ := yonedaEquiv b
    have hnat : ∀ j (a : A _⦋n + 1⦌), B.δ j (p.app _ a) = p.app _ (A.δ j a) := fun j a =>
      (ConcreteCategory.congr_hom (p.naturality (SimplexCategory.δ j).op) a).symm
    obtain ⟨a₁, ha₁, hpa⟩ := h n (y - p.app _ a₀) fun j => by
      have e := congrArg (fun v => yonedaEquiv (boundary.ι j ≫ v)) sq.w
      simp only [boundary.ι_ι_assoc, stdSimplex.yonedaEquiv_δ_comp] at e
      rw [map_sub, hnat, ha₀]
      exact sub_eq_zero.2 e.symm
    refine ⟨⟨⟨yonedaEquiv.symm (a₀ + a₁), ?_, yonedaEquiv.injective ?_⟩⟩⟩
    · refine boundary.hom_ext fun j => yonedaEquiv.injective ?_
      rw [boundary.ι_ι_assoc, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
      exact (map_add (A.δ j).hom a₀ a₁).trans (by rw [ha₀, ha₁, add_zero])
    · rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
      refine (map_add (p.app _).hom a₀ a₁).trans ?_
      rw [hpa, add_sub_cancel]

end Hom

/-- The complexes of simplicial abelian groups. -/
abbrev SimplicialComplexes : Type (u + 1) :=
  ChainComplex (SimplexCategoryᵒᵖ ⥤ AddCommGrpCat.{u}) ℤ

variable (C C' : SimplicialComplexes.{u})

/-- All spheres fill in each degree, and cycles with trivial faces on a horn have primitives
with trivial faces there. -/
structure IsFillable : Prop where
  /-- Spheres fill. -/
  sphere : ∀ (e : ℤ) (n : ℕ) (x : Fin (n + 2) → (C.X e).obj (op ⦋n⦌)),
    IsSphere (A := C.X e) x → ∃ y, ∀ j, SimplicialObject.δ (C.X e) j y = x j
  /-- Cycles with trivial horns have primitives with trivial horns. -/
  horn : ∀ (e e' : ℤ), e' + 1 = e → ∀ (n : ℕ) (v : Fin (n + 2))
    (z : (C.X e').obj (op ⦋n + 1⦌)), (∀ e'', (C.d e' e'').app _ z = 0) →
      (∀ j, j ≠ v → SimplicialObject.δ (C.X e') j z = 0) →
        ∃ w, (∀ j, j ≠ v → SimplicialObject.δ (C.X e) j w = 0) ∧ (C.d e e').app _ w = z

variable {C C'}

/-- A chain map induces isomorphisms on the homology of the vertices. -/
structure IsQuasiIsoAtVertices (Φ : C ⟶ C') : Prop where
  /-- A cycle whose image is a boundary is a boundary. -/
  injective : ∀ (e e' : ℤ), e' + 1 = e → ∀ (z : (C.X e').obj (op ⦋0⦌)) (y : (C'.X e).obj (op ⦋0⦌)),
    (∀ e'', (C.d e' e'').app _ z = 0) → (Φ.f e').app _ z = (C'.d e e').app _ y →
      ∃ w, (C.d e e').app _ w = z
  /-- Every cycle is homologous to the image of one. -/
  surjective : ∀ (e e' : ℤ), e' + 1 = e → ∀ z' : (C'.X e').obj (op ⦋0⦌),
    (∀ e'', (C'.d e' e'').app _ z' = 0) → ∃ z, (∀ e'', (C.d e' e'').app _ z = 0) ∧
      ∃ y, (C'.d e e').app _ y = z' - (Φ.f e').app _ z

/-- The differential vanishes on its image. -/
theorem d_app_d_app (C : SimplicialComplexes.{u}) (e e' e'' : ℤ) {d : SimplexCategoryᵒᵖ}
    (x : (C.X e).obj d) : (C.d e' e'').app d ((C.d e e').app d x) = 0 :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (C.d_comp_d e e' e'') d) x

/-- A chain map commutes with the differential. -/
theorem hom_app_d_app (Φ : C ⟶ C') (e e' : ℤ) {d : SimplexCategoryᵒᵖ} (x : (C.X e).obj d) :
    (Φ.f e').app d ((C.d e e').app d x) = (C'.d e e').app d ((Φ.f e).app d x) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (Φ.comm e e') d) x).symm

/-- Homomorphisms commute with faces. -/
theorem app_δ {A B : SimplicialObject AddCommGrpCat.{u}} (p : A ⟶ B) {n : ℕ} (j : Fin (n + 2))
    (x : A _⦋n + 1⦌) : p.app _ (A.δ j x) = B.δ j (p.app _ x) :=
  ConcreteCategory.congr_hom (p.naturality (SimplexCategory.δ j).op) x

/-- A family of faces of which only the last may be nonzero, that one having no faces, is a
sphere. -/
theorem isSphere_last {A : SimplicialObject AddCommGrpCat.{u}} : ∀ {n : ℕ} {z : A _⦋n⦌},
    HasNoFaces z → IsSphere (A := A) fun j => if j = Fin.last (n + 1) then z else 0
  | 0, _, _ => trivial
  | m + 1, z, hz => fun i j _ => by
    have h : ∀ (a : Fin (m + 2)) (x : A _⦋m + 1⦌), x = z ∨ x = 0 → A.δ a x = 0 := by
      rintro a x (rfl | rfl)
      · exact hz a
      · exact map_zero _
    refine (h i _ ?_).trans (h j _ ?_).symm <;> dsimp only <;> split_ifs <;> simp

/-- The faces of a simplex with all faces but the last zero have no faces. -/
theorem hasNoFaces_δ_last {A : SimplicialObject AddCommGrpCat.{u}} : ∀ {n : ℕ} {x : A _⦋n + 1⦌},
    (∀ j, j ≠ Fin.last (n + 1) → A.δ j x = 0) → HasNoFaces (A.δ (Fin.last (n + 1)) x)
  | 0, _, _ => trivial
  | m + 1, x, hx => fun l => by
    have e := ConcreteCategory.congr_hom
      (A.δ_comp_δ (i := l) (j := Fin.last (m + 1)) (Fin.le_last l)) x
    rw [Fin.succ_last] at e
    refine e.trans ?_
    change A.δ _ (A.δ l.castSucc x) = 0
    rw [hx _ (Fin.castSucc_lt_last l).ne, map_zero]

/-- Pairs without faces are differentials of pairs without faces. -/
theorem exists_primitive_noFaces (hC : IsFillable C) (hC' : IsFillable C') (Φ : C ⟶ C')
    (hΦ : IsQuasiIsoAtVertices Φ) : ∀ (n : ℕ) (e₂ e e' : ℤ), e + 1 = e₂ → e' + 1 = e →
    ∀ (r : (C.X e').obj (op ⦋n⦌)) (g : (C'.X e).obj (op ⦋n⦌)),
      (∀ e'', (C.d e' e'').app _ r = 0) → (Φ.f e').app _ r = (C'.d e e').app _ g →
      HasNoFaces (A := C.X e') r → HasNoFaces (A := C'.X e) g →
        ∃ (f : (C.X e).obj (op ⦋n⦌)) (u : (C'.X e₂).obj (op ⦋n⦌)),
          HasNoFaces (A := C.X e) f ∧ HasNoFaces (A := C'.X e₂) u ∧
            (C.d e e').app _ f = r ∧ (Φ.f e).app _ f - (C'.d e₂ e).app _ u = g
  | 0, e₂, e, e', h₂, h', r, g, hr, hrg, _, _ => by
    obtain ⟨f₀, hf₀⟩ := hΦ.injective e e' h' r g hr hrg
    have hcyc : ∀ e'', (C'.d e e'').app (op ⦋0⦌) ((Φ.f e).app _ f₀ - g) = 0 := fun e'' => by
      rw [map_sub, sub_eq_zero, ← hom_app_d_app]
      by_cases he : e'' = e'
      · subst he
        rw [hf₀, hrg]
      · rw [C.shape e e'' (fun hh => he (by simp [ComplexShape.down] at hh; omega)),
          C'.shape e e'' (fun hh => he (by simp [ComplexShape.down] at hh; omega))]
        simp
    obtain ⟨c, hc, y, hy⟩ := hΦ.surjective e₂ e h₂ _ hcyc
    refine ⟨f₀ - c, y, trivial, trivial, by rw [map_sub, hf₀, hc, sub_zero], ?_⟩
    rw [map_sub, hy]
    abel
  | n + 1, e₂, e, e', h₂, h', r, g, hr, hrg, hrF, hgF => by
    obtain ⟨f₁, hf₁F, hf₁⟩ := hC.horn e e' h' n (Fin.last (n + 1)) r hr fun j _ => hrF j
    have hcyc : ∀ e'', (C'.d e e'').app (op ⦋n + 1⦌) ((Φ.f e).app _ f₁ - g) = 0 := fun e'' => by
      rw [map_sub, sub_eq_zero, ← hom_app_d_app]
      by_cases he : e'' = e'
      · subst he
        rw [hf₁, hrg]
      · rw [C.shape e e'' (fun hh => he (by simp [ComplexShape.down] at hh; omega)),
          C'.shape e e'' (fun hh => he (by simp [ComplexShape.down] at hh; omega))]
        simp
    obtain ⟨u₁, hu₁F, hu₁⟩ := hC'.horn e₂ e h₂ n (Fin.last (n + 1)) _ hcyc fun j hj => by
      rw [map_sub, ← app_δ, hf₁F j hj, map_zero, hgF j, sub_zero]
    -- the last faces
    obtain ⟨f', u', hf'F, hu'F, hf', hu'⟩ := exists_primitive_noFaces hC hC' Φ hΦ n (e₂ + 1) e₂ e
      rfl h₂ (SimplicialObject.δ (C.X e) (Fin.last (n + 1)) f₁)
      (SimplicialObject.δ (C'.X e₂) (Fin.last (n + 1)) u₁)
      (fun e'' => by
        rw [app_δ]
        by_cases he : e'' = e'
        · subst he
          rw [hf₁]
          exact hrF _
        · rw [C.shape e e'' (fun hh => he (by simp [ComplexShape.down] at hh; omega))]
          simp)
      (by rw [app_δ, app_δ, hu₁, map_sub, hgF, sub_zero])
      (hasNoFaces_δ_last hf₁F) (hasNoFaces_δ_last hu₁F)
    obtain ⟨f₂, hf₂⟩ := hC.sphere e₂ n _ (isSphere_last hf'F)
    obtain ⟨u₂, hu₂⟩ := hC'.sphere (e₂ + 1) n _ (isSphere_last hu'F)
    refine ⟨f₁ - (C.d e₂ e).app _ f₂,
      u₁ - (Φ.f e₂).app _ f₂ + (C'.d (e₂ + 1) e₂).app _ u₂, fun j => ?_, fun j => ?_, ?_, ?_⟩
    · rw [map_sub, ← app_δ, hf₂]
      split_ifs with hj
      · subst hj
        rw [hf', sub_self]
      · rw [hf₁F j hj, map_zero, sub_zero]
    · rw [map_add, map_sub, ← app_δ, ← app_δ, hf₂, hu₂]
      split_ifs with hj
      · subst hj
        rw [← hu']
        abel
      · rw [hu₁F j hj, map_zero, map_zero, sub_zero, add_zero]
    · rw [map_sub, hf₁, d_app_d_app, sub_zero]
    · rw [map_sub, map_add, map_sub, d_app_d_app, ← hom_app_d_app, hu₁]
      abel

/-- The cycles of a degree, as a simplicial abelian group. -/
noncomputable def cyclesObj (C : SimplicialComplexes.{u}) (e : ℤ) :
    SimplexCategoryᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj d := AddCommGrpCat.of (⨅ e'', ((C.d e e'').app d).hom.ker : AddSubgroup ((C.X e).obj d))
  map θ := AddCommGrpCat.ofHom
    ((((C.X e).map θ).hom.comp (AddSubgroup.subtype _)).codRestrict _ fun x => by
      simp only [AddSubgroup.mem_iInf, AddMonoidHom.mem_ker]
      intro e''
      refine (ConcreteCategory.congr_hom ((C.d e e'').naturality θ) x.1).trans ?_
      exact (congrArg ((C.X e'').map θ) (AddSubgroup.mem_iInf.1 x.2 e'')).trans (map_zero _))
  map_id d := by
    ext x
    exact ConcreteCategory.congr_hom ((C.X e).map_id d) x.1
  map_comp θ θ' := by
    ext x
    exact ConcreteCategory.congr_hom ((C.X e).map_comp θ θ') x.1

/-- The differential, onto the cycles. -/
noncomputable def toCycles (C : SimplicialComplexes.{u}) (e e' : ℤ) : C.X e ⟶ cyclesObj C e' where
  app d := AddCommGrpCat.ofHom (((C.d e e').app d).hom.codRestrict _ fun x => by
    simp only [AddSubgroup.mem_iInf, AddMonoidHom.mem_ker]
    exact fun e'' => d_app_d_app C e e' e'' x)
  naturality d d' θ := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => ?_)
    exact Subtype.ext (ConcreteCategory.congr_hom ((C.d e e').naturality θ) x)

/-- In a fillable complex the differential is a Kan fibration onto the cycles. -/
theorem IsFillable.fibration_d (hC : IsFillable C) {e e' : ℤ} (h : e' + 1 = e) :
    Fibration (Functor.whiskerRight (toCycles C e e') (forget AddCommGrpCat.{u}) :
      setOf (C.X e) ⟶ setOf (cyclesObj C e')) :=
  fibration_addCommGrp (toCycles C e e') fun n v b hb => by
    obtain ⟨w, hw, hwb⟩ := hC.horn e e' h n v b.1 (fun e'' => AddSubgroup.mem_iInf.1 b.2 e'')
      fun j hj => congrArg Subtype.val (hb j hj)
    exact ⟨w, hw, Subtype.ext hwb⟩

variable (Φ : C ⟶ C')

/-- The pairs of a degree and the next one. -/
noncomputable def pairObj (e₂ e : ℤ) : SimplexCategoryᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj d := AddCommGrpCat.of ((C.X e).obj d × (C'.X e₂).obj d)
  map θ := AddCommGrpCat.ofHom (((C.X e).map θ).hom.prodMap ((C'.X e₂).map θ).hom)
  map_id d := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => ?_)
    exact (Prod.ext (ConcreteCategory.congr_hom ((C.X e).map_id d) x.1 :)
      (ConcreteCategory.congr_hom ((C'.X e₂).map_id d) x.2 :))
  map_comp θ θ' := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => ?_)
    exact (Prod.ext (ConcreteCategory.congr_hom ((C.X e).map_comp θ θ') x.1 :)
      (ConcreteCategory.congr_hom ((C'.X e₂).map_comp θ θ') x.2 :))

/-- The pairs `(r, g)` with `d r = 0` and `Φ r = d g`. -/
noncomputable def pairCycles (e e' : ℤ) : SimplexCategoryᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj d := AddCommGrpCat.of ({
    carrier := {x | (∀ e'', (C.d e' e'').app d x.1 = 0) ∧
      (Φ.f e').app d x.1 = (C'.d e e').app d x.2}
    add_mem' := fun {x y} hx hy => ⟨fun e'' => by simp [hx.1 e'', hy.1 e''],
      by simp [hx.2, hy.2]⟩
    zero_mem' := ⟨fun e'' => by simp, by simp⟩
    neg_mem' := fun {x} hx => ⟨fun e'' => by simp [hx.1 e''], by simp [hx.2]⟩ } :
      AddSubgroup ((C.X e').obj d × (C'.X e).obj d))
  map θ := AddCommGrpCat.ofHom
    (((((C.X e').map θ).hom.prodMap ((C'.X e).map θ).hom).comp
      (AddSubgroup.subtype _)).codRestrict _ fun x => by
      refine ⟨fun e'' => ?_, ?_⟩
      · exact (ConcreteCategory.congr_hom ((C.d e' e'').naturality θ) x.1.1).trans
          ((congrArg ((C.X e'').map θ) (x.2.1 e'')).trans (map_zero _))
      · exact ((ConcreteCategory.congr_hom ((Φ.f e').naturality θ) x.1.1).trans
          (congrArg ((C'.X e').map θ) x.2.2)).trans
            (ConcreteCategory.congr_hom ((C'.d e e').naturality θ) x.1.2).symm)
  map_id d := by
    ext x
    · exact ConcreteCategory.congr_hom ((C.X e').map_id d) x.1.1
    · exact ConcreteCategory.congr_hom ((C'.X e).map_id d) x.1.2
  map_comp θ θ' := by
    ext x
    · exact ConcreteCategory.congr_hom ((C.X e').map_comp θ θ') x.1.1
    · exact ConcreteCategory.congr_hom ((C'.X e).map_comp θ θ') x.1.2

/-- The differential of pairs, `(f, u) ↦ (d f, Φ f - d u)`. -/
noncomputable def pairD (e₂ e e' : ℤ) : pairObj (C := C) (C' := C') e₂ e ⟶ pairCycles Φ e e' where
  app d := AddCommGrpCat.ofHom (AddMonoidHom.codRestrict
    ((((C.d e e').app d).hom.comp (AddMonoidHom.fst _ _)).prod
      (((Φ.f e).app d).hom.comp (AddMonoidHom.fst _ _) -
        ((C'.d e₂ e).app d).hom.comp (AddMonoidHom.snd _ _))) _ fun x => by
      refine ⟨fun e'' => d_app_d_app C e e' e'' x.1, ?_⟩
      change (Φ.f e').app d ((C.d e e').app d x.1) =
        (C'.d e e').app d ((Φ.f e).app d x.1 - (C'.d e₂ e).app d x.2)
      rw [map_sub, d_app_d_app, sub_zero, hom_app_d_app])
  naturality d d' θ := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => ?_)
    refine Subtype.ext (Prod.ext ?_ ?_)
    · exact ConcreteCategory.congr_hom ((C.d e e').naturality θ) x.1
    · refine Eq.trans ?_ (map_sub ((C'.X e).map θ).hom _ _).symm
      exact congrArg₂ (· - ·) (ConcreteCategory.congr_hom ((Φ.f e).naturality θ) x.1)
        (ConcreteCategory.congr_hom ((C'.d e₂ e).naturality θ) x.2)

variable {Φ}

/-- The differential of pairs has the right lifting property against monomorphisms. -/
theorem rlp_monomorphisms_pairD (hC : IsFillable C) (hC' : IsFillable C')
    (hΦ : IsQuasiIsoAtVertices Φ) {e₂ e e' : ℤ} (h₂ : e + 1 = e₂) (h' : e' + 1 = e) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (Functor.whiskerRight (pairD Φ e₂ e e') (forget AddCommGrpCat.{u}) :
        setOf (pairObj e₂ e) ⟶ setOf (pairCycles Φ e e')) :=
  rlp_monomorphisms_addCommGrp (pairD Φ e₂ e e')
    (fun n x hx => by
      obtain ⟨y, hy⟩ := hC.sphere e n (fun j => (x j).1) (by
        cases n with
        | zero => trivial
        | succ m => exact fun i j h => congrArg Prod.fst (hx i j h))
      obtain ⟨y', hy'⟩ := hC'.sphere e₂ n (fun j => (x j).2) (by
        cases n with
        | zero => trivial
        | succ m => exact fun i j h => congrArg Prod.snd (hx i j h))
      exact ⟨(y, y'), fun j => Prod.ext (hy j) (hy' j)⟩)
    (fun b => by
      obtain ⟨f, u, -, -, hf, hu⟩ := exists_primitive_noFaces hC hC' Φ hΦ 0 e₂ e e' h₂ h'
        b.1.1 b.1.2 b.2.1 b.2.2 trivial trivial
      exact ⟨(f, u), Subtype.ext (Prod.ext hf hu)⟩)
    fun n b hb => by
      obtain ⟨f, u, hfF, huF, hf, hu⟩ := exists_primitive_noFaces hC hC' Φ hΦ (n + 1) e₂ e e' h₂ h'
        b.1.1 b.1.2 b.2.1 b.2.2 (fun j => congrArg (fun y => y.1.1) (hb j))
        (fun j => congrArg (fun y => y.1.2) (hb j))
      exact ⟨(f, u), fun j => Prod.ext (hfF j) (huF j), Subtype.ext (Prod.ext hf hu)⟩

/-- Relative primitives: a compatible pair over `K` with a primitive on `S ⊆ K` has a primitive
on `K` that extends it. -/
theorem exists_relative_primitive (hC : IsFillable C) (hC' : IsFillable C')
    (hΦ : IsQuasiIsoAtVertices Φ) {e₂ e e' : ℤ} (h₂ : e + 1 = e₂) (h' : e' + 1 = e)
    {K : SSet.{u}} (S : K.Subcomplex) (r : K ⟶ setOf (C.X e')) (g : K ⟶ setOf (C'.X e))
    (hr : ∀ d (x : K.obj d) e'', (C.d e' e'').app d (r.app d x) = 0)
    (hrg : ∀ d (x : K.obj d), (Φ.f e').app d (r.app d x) = (C'.d e e').app d (g.app d x))
    (f₀ : (S : SSet.{u}) ⟶ setOf (C.X e)) (u₀ : (S : SSet.{u}) ⟶ setOf (C'.X e₂))
    (hf₀ : ∀ d (x : S.obj d), (C.d e e').app d (f₀.app d x) = r.app d x.1)
    (hu₀ : ∀ d (x : S.obj d),
      (Φ.f e).app d (f₀.app d x) - (C'.d e₂ e).app d (u₀.app d x) = g.app d x.1) :
    ∃ (f : K ⟶ setOf (C.X e)) (u : K ⟶ setOf (C'.X e₂)), S.ι ≫ f = f₀ ∧ S.ι ≫ u = u₀ ∧
      (∀ d (x : K.obj d), (C.d e e').app d (f.app d x) = r.app d x) ∧
        ∀ d (x : K.obj d), (Φ.f e).app d (f.app d x) - (C'.d e₂ e).app d (u.app d x) =
          g.app d x := by
  let b : K ⟶ setOf (pairCycles Φ e e') :=
    { app := fun d => ↾fun x => ⟨(r.app d x, g.app d x), hr d x, hrg d x⟩
      naturality := fun d d' θ => by
        ext x
        exact Subtype.ext (Prod.ext (NatTrans.naturality_apply r θ x :)
          (NatTrans.naturality_apply g θ x :)) }
  let t : (S : SSet.{u}) ⟶ setOf (pairObj e₂ e) :=
    { app := fun d => ↾fun x => (f₀.app d x, u₀.app d x)
      naturality := fun d d' θ => by
        ext x
        exact Prod.ext (NatTrans.naturality_apply f₀ θ x :) (NatTrans.naturality_apply u₀ θ x :) }
  have sq : CommSq t S.ι
      (Functor.whiskerRight (pairD Φ e₂ e e') (forget AddCommGrpCat.{u})) b := ⟨by
    ext d x
    exact Subtype.ext (Prod.ext (hf₀ d x) (hu₀ d x))⟩
  have := rlp_monomorphisms_pairD hC hC' hΦ h₂ h' S.ι
    (MorphismProperty.monomorphisms.infer_property _)
  refine ⟨{ app := fun d => ↾fun x => (sq.lift.app d x).1
            naturality := fun d d' θ => by
              ext x
              exact congrArg Prod.fst (NatTrans.naturality_apply sq.lift θ x :) },
    { app := fun d => ↾fun x => (sq.lift.app d x).2
      naturality := fun d d' θ => by
        ext x
        exact congrArg Prod.snd (NatTrans.naturality_apply sq.lift θ x :) }, ?_, ?_, ?_, ?_⟩
  · ext d x
    exact congrArg Prod.fst (ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left d) x)
  · ext d x
    exact congrArg Prod.snd (ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left d) x)
  · exact fun d x => congrArg (fun y => y.1.1)
      (ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_right d) x)
  · exact fun d x => congrArg (fun y => y.1.2)
      (ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_right d) x)

end DerivedGeometry
