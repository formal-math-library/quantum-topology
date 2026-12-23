import Canon.Lemmas.DerivedGeometry.DeRhamPoint
import Canon.Lemmas.DerivedGeometry.DGModule.NonzeroModule
import Canon.Lemmas.InfinityCat.CoherentNerveClasses
import Canon.Lemmas.FurtherNotions.PerfectStacks.ModulesStable

/-!
# Shears of a sum of two equal modules

The identity of `L ⊕ L` plus `n` times the map from the second summand to the first is an
automorphism of the split extension of `L` by `L`.  So a character of a group with values in the
integers gives an action on the square of this extension, trivial on both ends.  If the class of a
shear in the homotopy category of modules is the identity, then multiplication by `n` is zero on the
homology of `L`; for the ground ring this means `n = 0`.

## Main definitions and results

* `ComplementaryLemmas.ContractiblePrestack.shear`
* `ComplementaryLemmas.ContractiblePrestack.shearFunctor`: the action on the square.
* `ComplementaryLemmas.ContractiblePrestack.homologyMap_eq_of_homMk_shear`
* `ComplementaryLemmas.ContractiblePrestack.eq_zero_of_homologyMap_unit`
-/

universe u

open CategoryTheory Limits SSet
open DerivedGeometry DerivedGeometry.SemifreeModule FurtherNotions.PerfectModules
open CoherentNerve (nerveEdge)

attribute [local instance 2000] Preorder.smallCategory

noncomputable section

namespace ComplementaryLemmas.ContractiblePrestack

section Shear

variable {D : Type*} [Category* D] [Preadditive D] {L : D} (c : BinaryBicone L L) (m n : ℤ)

/-- The identity of a direct sum plus a multiple of the map from the second summand to the first. -/
def shear : c.pt ⟶ c.pt :=
  𝟙 _ + n • (c.snd ≫ c.inl)

/-- The shear with factor zero is the identity. -/
theorem shear_zero : shear c 0 = 𝟙 _ := by
  rw [shear, zero_smul, add_zero]

/-- The factors of shears add up. -/
theorem shear_comp : shear c m ≫ shear c n = shear c (m + n) := by
  simp [shear, add_smul, add_assoc, add_left_comm, add_comm]

/-- A shear fixes the first summand. -/
theorem inl_shear : c.inl ≫ shear c n = c.inl := by
  simp [shear]

/-- A shear is the identity on the quotient. -/
theorem shear_snd : shear c n ≫ c.snd = c.snd := by
  simp [shear]

end Shear

variable {k : Type u} [CommRing k]

/-- The second summand is the quotient of a direct sum by the first one. -/
theorem isCellQuotient_sumBicone {A : DGAlgCat.{u} k} (L W : SemifreeModule A) :
    IsCellQuotient (P := W) (mapBasis (M := L) (M' := sigma (cylinderEnds L W))
      (fun i => ⟨⟨true⟩, i⟩) (fun _ => rfl) fun _ => rfl) (sumBicone L W).snd
        (fun i => ⟨⟨true⟩, i⟩) fun i => ⟨⟨false⟩, i⟩ where
  injective := sigma_mk_injective (β := fun b => (cylinderEnds L W b).basis) (i := ⟨true⟩)
  injective_section := sigma_mk_injective (β := fun b => (cylinderEnds L W b).basis) (i := ⟨false⟩)
  range_section := by
    ext ⟨⟨b⟩, i⟩
    refine ⟨?_, fun h => ?_⟩
    · rintro ⟨j, hj⟩ ⟨j', hj'⟩
      exact absurd (congrArg (fun p => p.1.down) (hj'.trans hj.symm)) (by simp)
    · cases b
      · exact ⟨i, rfl⟩
      · exact absurd ⟨i, rfl⟩ h
  degree _ := rfl
  degree_section _ := rfl
  map_gen := mapBasis_gen _ _ _
  proj_incl i := by
    have h := congrArg (fun t : L.toDGModule ⟶ W.toDGModule => t.toLinearMap (L.gen i).val)
      (sumBicone L W).inl_snd
    rw [DGModule.comp_apply] at h
    exact (congrArg (sumBicone L W).snd.toLinearMap
      (sigmaIncl_gen (cylinderEnds L W) ⟨true⟩ i)).symm.trans h
  proj_gen i := by
    have h := congrArg (fun t : W.toDGModule ⟶ W.toDGModule => t.toLinearMap (W.gen i).val)
      (sumBicone L W).inr_snd
    rw [DGModule.comp_apply] at h
    exact (congrArg (sumBicone L W).snd.toLinearMap
      (sigmaIncl_gen (cylinderEnds L W) ⟨false⟩ i)).symm.trans h

variable {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} (L Z : (semifreeModules R).Obj)

/-- The direct sum of a module with itself, as a diagram of modules. -/
abbrev double : BinaryBicone (toDGModule (L : SemifreeModule R.1.obj))
    (toDGModule (L : SemifreeModule R.1.obj)) :=
  sumBicone (L : SemifreeModule R.1.obj) (L : SemifreeModule R.1.obj)

/-- The direct sum of a module with itself. -/
abbrev doubleObj : (semifreeModules R).Obj :=
  sigma (cylinderEnds (L : SemifreeModule R.1.obj) (L : SemifreeModule R.1.obj))

/-- A shear as a map of the category of modules. -/
abbrev shearHom (n : ℤ) : doubleObj L ⟶ doubleObj L :=
  moduleHom (shear (double L) n)

/-- The action of a group on the square of the split extension of a module by itself that a
character with values in the integers gives. -/
def shearFunctor {G : Type (u + 1)} [Group G] (χ : G →* Multiplicative ℤ) :
    SingleObj G ⥤ Fin 2 × Fin 2 ⥤ (semifreeModules R).Obj where
  obj _ := nullSquare (L := L) (K := doubleObj L) (P := L) Z (i := (double L).inl)
    (q := (double L).snd) (double L).inl_snd
  map g := FurtherTheory.StrictSpans.squareHom (𝟙 L) (shearHom L (χ g).toAdd) (𝟙 Z) (𝟙 L)
    ((moduleHom_comp _ _).symm.trans ((congrArg moduleHom (inl_shear (double L) _)).trans
      (Category.id_comp _).symm)) ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans ((congrArg moduleHom (shear_snd (double L) _)).symm.trans
      (moduleHom_comp _ _))) ((Category.comp_id _).trans (Category.id_comp _).symm)
  map_id _ := by
    refine NatTrans.ext (funext fun ⟨a, b⟩ => ?_)
    fin_cases a <;> fin_cases b
    · rfl
    · rfl
    · exact (congrArg (shearHom L) (congrArg Multiplicative.toAdd (map_one χ))).trans
        ((congrArg moduleHom (shear_zero (double L))).trans (moduleHom_id (doubleObj L)))
    · rfl
  map_comp f g := by
    refine NatTrans.ext (funext fun ⟨a, b⟩ => ?_)
    fin_cases a <;> fin_cases b
    · exact (Category.comp_id _).symm
    · exact (Category.comp_id _).symm
    · exact (congrArg (shearHom L) (congrArg Multiplicative.toAdd
        ((map_mul χ g f).trans (mul_comm _ _)))).trans
          ((congrArg moduleHom (shear_comp (double L) _ _)).symm.trans (moduleHom_comp _ _))
    · exact (Category.comp_id _).symm

/-- The value of homology at a map of modules. -/
theorem moduleHomologyFunctor_map_moduleHom {M N : (semifreeModules R).Obj}
    (f : toDGModule (M : SemifreeModule R.1.obj) ⟶ toDGModule (N : SemifreeModule R.1.obj)) :
    (moduleHomologyFunctor R).map (moduleHom f) = ModuleCat.ofHom (DGModule.homologyMap f) :=
  ModuleCat.hom_ext (congrArg DGModule.homologyMap (strictHom_eq
    ((congrArg toMapSimplex (CoherentNerve.constSimplex_zero (moduleHom f)).symm).trans
      (toMapSimplex_constSimplex_moduleHom f))))

variable [Algebra ℚ k]

variable {L} in
/-- A shear with the class of the identity comes from a multiple of the identity that is zero on
homology. -/
theorem homologyMap_eq_of_homMk_shear {n : ℤ}
    (h : Truncated.HomotopyCategory.homMk (nerveEdge (shearHom L n)).toTruncated = 𝟙 _) :
    DGModule.homologyMap (n • 𝟙 (toDGModule (L : SemifreeModule R.1.obj))) =
      DGModule.homologyMap (0 : toDGModule (L : SemifreeModule R.1.obj) ⟶ _) := by
  have : Quasicategory (SimplicialNerve (semifreeModules R).Obj) :=
    CoherentNerve.quasicategory_simplicialNerve
  let F := moduleHomologyFunctor R
  let c := double L
  let one : doubleObj L ⟶ doubleObj L := moduleHom (𝟙 c.pt)
  have h₁ : F.map (shearHom L n) = F.map one := by
    obtain ⟨e, he₁, he₀⟩ := (CoherentNerve.homMk_nerveEdge_eq_iff one (shearHom L n)).1 (by
      have hid : nerveEdge one = SSet.Edge.id _ := SSet.Edge.ext
        ((congrArg (fun f => (nerveEdge f).edge) (moduleHom_id (doubleObj L))).trans
          (CoherentNerve.nerveEdge_id _))
      rw [h, hid]
      exact (Truncated.HomotopyCategory.homMk_id _).symm)
    have he := isConstantOnEdges_moduleHomologyFunctor R e
    rw [he₁, he₀, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at he
    exact he.symm
  have h₂ : ∀ s : c.pt ⟶ c.pt, F.map (moduleHom (M := L) (N := L) (c.inr ≫ s ≫ c.fst)) =
      F.map (moduleHom (N := doubleObj L) c.inr) ≫
        F.map (moduleHom (M := doubleObj L) (N := doubleObj L) s) ≫
          F.map (moduleHom (M := doubleObj L) c.fst) := fun s =>
    (congrArg F.map ((moduleHom_comp (N := doubleObj L) c.inr (s ≫ c.fst)).trans
      (congrArg (_ ≫ ·) (moduleHom_comp (M := doubleObj L) (N := doubleObj L) s c.fst)))).trans
        ((F.map_comp _ _).trans (congrArg (_ ≫ ·) (F.map_comp _ _)))
  have h₃ := (h₂ (shear c n)).trans ((congrArg (fun t => _ ≫ t ≫ _) h₁).trans (h₂ (𝟙 _)).symm)
  have h₄ : c.inr ≫ shear c n ≫ c.fst = n • 𝟙 _ := by
    simp [shear]
  have h₅ : c.inr ≫ 𝟙 _ ≫ c.fst = 0 := by
    simp
  rw [h₄, h₅] at h₃
  exact congrArg ModuleCat.Hom.hom ((moduleHomologyFunctor_map_moduleHom _).symm.trans
    (h₃.trans (moduleHomologyFunctor_map_moduleHom _)))

/-- A multiple of the identity of the ground ring that is zero on homology is zero. -/
theorem eq_zero_of_homologyMap_unit [Nontrivial k] {n : ℤ}
    (h : DGModule.homologyMap (n • 𝟙 (SemifreeModule.unit (groundAlgebra k).obj).toDGModule) =
      DGModule.homologyMap (0 : (SemifreeModule.unit (groundAlgebra k).obj).toDGModule ⟶ _)) :
    n = 0 := by
  let P := SemifreeModule.unit (groundAlgebra k).obj
  let x : P.toDGModule.carrier := Finsupp.single PUnit.unit 1
  have hd : ∀ z : P.toDGModule.carrier, P.toDGModule.d z = 0 := fun z => by
    change SemifreeModule.extendD _ _ z = 0
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, hx, hy, add_zero]
    | single i c =>
      rw [SemifreeModule.extendD_single]
      change Finsupp.single i ((groundAlgebra k).obj.d c) + Twist.twist _ c • (0 : _ →₀ _) = 0
      rw [smul_zero, add_zero, show (groundAlgebra k).obj.d c = 0 from rfl, Finsupp.single_zero]
  let xc : P.toDGModule.cycles 0 :=
    ⟨x, SemifreeModule.single_mem _ (SetLike.one_mem_graded _) (zero_add _), hd x⟩
  obtain ⟨w, -, hw⟩ := QuotientAddGroup.eq_iff_sub_mem.1
    (congrArg (fun φ => φ (QuotientAddGroup.mk xc)) h)
  rw [hd] at hw
  let ev : (P.toDGModule ⟶ P.toDGModule) →+ P.toDGModule.carrier :=
    AddMonoidHom.mk' (fun f => f.toLinearMap x) fun _ _ => rfl
  have hx : n • x = 0 := ((map_zsmul ev n (𝟙 _)).symm.trans (sub_zero _).symm).trans hw.symm
  have := algebraRat.charZero k
  have h₁ : n • (1 : k) = 0 := (congrArg (n • ·) Finsupp.single_eq_same.symm).trans
    (congrArg (fun z : PUnit →₀ k => z PUnit.unit) hx)
  rwa [zsmul_one, Int.cast_eq_zero] at h₁

end ComplementaryLemmas.ContractiblePrestack

end
