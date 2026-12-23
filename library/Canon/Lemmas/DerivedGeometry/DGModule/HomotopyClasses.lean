import Canon.Lemmas.DerivedGeometry.DGModule.Cone
import Canon.Lemmas.DerivedGeometry.DGModule.MappingHomotopy

/-!
# Edges between maps of semifree modules are homotopies

For semifree modules over a commutative dg algebra over a `ℚ`-algebra, with no bound on degrees,
two maps are joined by an edge in the space of maps exactly when their difference is a boundary
in the complex of maps.  From a homotopy one gets an edge by lifting through the face `0`; from
an edge one gets a homotopy by extending it over the cone of the identity of the source.

## Main results

* `DerivedGeometry.DGModule.exists_edge_of_homClass_eq`;
* `DerivedGeometry.DGModule.homClass_eq_of_edge`.
-/

universe u

open CategoryTheory Opposite Simplicial

namespace DerivedGeometry.DGModule

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} {M N : SemifreeModule R.obj}

/-- Homotopic maps are joined by an edge of the space of maps. -/
theorem exists_edge_of_homClass_eq {f g : M.toDGModule ⟶ N.toDGModule}
    (h : homClass (homCycleOfHom f) = homClass (homCycleOfHom g)) :
    ∃ e : LevelHom M N (op ⦋1⦌),
      pullbackMap (SimplexCategory.δ 1).op e = levelHom f (op ⦋0⦌) ∧
        pullbackMap (SimplexCategory.δ 0).op e = levelHom g (op ⦋0⦌) := by
  let c : homCycles M.toDGModule N.toDGModule 0 := homCycleOfHom (g - f)
  have hc : homClass c = 0 := by
    rw [show c = homCycleOfHom g - homCycleOfHom f from Subtype.ext rfl]
    exact (QuotientAddGroup.mk_sub _ _ _).trans (sub_eq_zero.2 h.symm)
  obtain ⟨w, hw, hdw⟩ := (homClass_eq_zero_iff c).1 hc
  obtain ⟨y, hy₀, hy⟩ := exists_faceZero_eq_of_homD (levelHom (g - f) (op ⦋0⦌))
    (h := (toLevel N (op ⦋0⦌)).comp w)
    ⟨fun hx => toLevel_mem (hw.1 hx), fun {_ a} ha x => by
      show toLevel N (op ⦋0⦌) (w (a • x)) = _
      rw [hw.2 ha, map_zsmul, toLevel_smul]
      rfl⟩
    (fun _ => trivial)
    (AddMonoidHom.ext fun x => by
      show (levelMod N (op ⦋0⦌)).toDGModule.d (toLevel N _ (w x)) -
        ((1 : ℤ).negOnePow : ℤ) • toLevel N _ (w (M.toDGModule.d x)) =
          (levelHom (g - f) (op ⦋0⦌)).toLinearMap (toLevel M _ x)
      rw [levelHom_toLevel, ← toLevel_d, ← map_zsmul, ← map_sub]
      exact congrArg _ (DFunLike.congr_fun hdw x))
  refine ⟨y + levelHom f (op ⦋1⦌), ?_, ?_⟩
  · rw [pullbackMap_add, hy 1 one_ne_zero, pullbackMap_levelHom, zero_add]
  · rw [pullbackMap_add, hy₀, pullbackMap_levelHom, ← levelHom_add, sub_add_cancel]

/-- A map out of the cone of the identity makes its restriction null homotopic. -/
theorem homClass_coneIncl_comp_eq_zero
    (G : (SemifreeModule.cone (𝟙 M.toDGModule)).toDGModule ⟶ N.toDGModule) :
    homClass (homCycleOfHom (SemifreeModule.coneIncl (𝟙 M.toDGModule) ≫ G)) = 0 := by
  let C := SemifreeModule.cone (𝟙 M.toDGModule)
  let v : M.basis → N.toDGModule.carrier := fun i => G.toLinearMap (C.gen (Sum.inr i)).val
  have hv : ∀ i, v i ∈ N.toDGModule.deg (M.degree i + 1) := fun i =>
    G.map_mem (C.gen_mem (Sum.inr i : M.basis ⊕ M.basis))
  have hH := SemifreeModule.gradedExtend_mem (M := M) (N := N.toDGModule) (n := 1) hv
  refine (homClass_eq_zero_iff _).2 ⟨_, hH, ?_⟩
  refine AddMonoidHom.ext fun x => SemifreeModule.apply_eq_of_support
    (homD_one_mem_homCycles hH).1 (homCycleOfHom _).2.1 x fun i _ => ?_
  rw [homD_apply, SemifreeModule.gradedExtend_gen, M.d_gen, Int.negOnePow_one]
  show N.toDGModule.d (v i) - ((-1 : ℤˣ) : ℤ) •
    M.gradedExtend N.toDGModule 1 v (M.differential i) =
      (SemifreeModule.coneIncl (𝟙 M.toDGModule) ≫ G).toLinearMap (M.gen i).val
  rw [DGModule.comp_apply, Units.val_neg, Units.val_one, neg_smul, one_smul, sub_neg_eq_add]
  have hd := C.d_apply_gen G (Sum.inr i : M.basis ⊕ M.basis)
  refine ((congrArg (· + _) hd).trans ?_).trans (congrArg G.toLinearMap
    (SemifreeModule.mapBasis_gen (M := M) (M' := C) Sum.inl (fun _ => rfl) (fun _ => rfl) i)).symm
  refine (congrArg (· + _) (map_sub (Finsupp.linearCombination R.obj.carrier
    fun p : M.basis ⊕ M.basis => G.toLinearMap (C.gen p).val)
    (Finsupp.mapDomain Sum.inl (SemifreeModule.genValue (𝟙 M.toDGModule) i))
    (SemifreeModule.coneShift (M.differential i)))).trans ?_
  rw [show (SemifreeModule.coneShift (N := M) (M.differential i)) =
      ((M.differential i).mapRange (Twist.twist R.obj) (map_zero _)).mapDomain Sum.inr from rfl,
    Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_mapDomain,
    show M.gradedExtend N.toDGModule 1 v (M.differential i) = Finsupp.linearCombination
      R.obj.carrier v ((M.differential i).mapRange (Twist.twistPow R.obj 1) (map_zero _)) from rfl,
    show SemifreeModule.genValue (𝟙 M.toDGModule) i = Finsupp.single i 1 from rfl,
    Finsupp.linearCombination_single, one_smul]
  rw [show (M.differential i).mapRange (Twist.twistPow R.obj 1) (map_zero _) =
      (M.differential i).mapRange (Twist.twist R.obj) (map_zero _) from
    Finsupp.ext fun l => by simp [Twist.twist_eq_twistPow]]
  exact sub_add_cancel _ _

variable [Algebra ℚ k]

/-- Maps joined by an edge of the space of maps are homotopic. -/
theorem homClass_eq_of_edge {f g : M.toDGModule ⟶ N.toDGModule} (e : LevelHom M N (op ⦋1⦌))
    (h₁ : pullbackMap (SimplexCategory.δ 1).op e = levelHom f (op ⦋0⦌))
    (h₀ : pullbackMap (SimplexCategory.δ 0).op e = levelHom g (op ⦋0⦌)) :
    homClass (homCycleOfHom f) = homClass (homCycleOfHom g) := by
  have h0 : levelHom (0 : M.toDGModule ⟶ N.toDGModule) (op ⦋0⦌) = 0 := by
    have h := levelHom_add (d := op ⦋0⦌) (0 : M.toDGModule ⟶ N.toDGModule) 0
    rwa [zero_add, left_eq_add] at h
  let e' : LevelHom M N (op ⦋0 + 1⦌) := e + levelHom (-f) (op ⦋1⦌)
  have he' : ∀ j (t : M.toDGModule ⟶ N.toDGModule),
      pullbackMap (SimplexCategory.δ j).op e = levelHom t (op ⦋0⦌) →
      pullbackMap (SimplexCategory.δ j).op e' = levelHom (t + -f) (op ⦋0⦌) := fun j t ht => by
    rw [pullbackMap_add, ht, pullbackMap_levelHom, levelHom_add]
  obtain ⟨F, hF, hFe⟩ := exists_extend_horn_zero (M := M) (N := N)
    (M' := SemifreeModule.cone (𝟙 M.toDGModule)) Sum.inl (fun _ => rfl)
    (fun _ => rfl) (0 : Fin 2) Sum.inl_injective e' fun j hj => by
      obtain rfl : j = (1 : Fin 2) := Fin.eq_one_of_ne_zero j hj
      rw [he' 1 f h₁, add_neg_cancel, h0]
  obtain ⟨G, hG⟩ := levelHom_bijective_zero.2 (pullbackMap (SimplexCategory.δ 0).op F)
  have h := homClass_coneIncl_comp_eq_zero G
  have hG' : SemifreeModule.coneIncl (𝟙 M.toDGModule) ≫ G = g + -f := by
    refine levelHom_bijective_zero.1 ((levelHom_comp _ _).trans ?_)
    rw [show levelHom G (op ⦋0⦌) = pullbackMap (SimplexCategory.δ 0).op F from hG,
      levelHom_comp_pullbackMap]
    exact (congrArg _ hFe).trans (he' 0 g h₀)
  rw [hG'.trans (sub_eq_add_neg g f).symm] at h
  have hsub : homCycleOfHom (g - f) = homCycleOfHom g - homCycleOfHom f := Subtype.ext rfl
  rw [hsub] at h
  exact (sub_eq_zero.1 ((QuotientAddGroup.mk_sub _ _ _).symm.trans h)).symm

end DerivedGeometry.DGModule
