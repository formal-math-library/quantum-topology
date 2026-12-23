import Canon.Lemmas.DerivedGeometry.AnimatedDG.LinearSuspension.MooreEquivalence
import Canon.Lemmas.DerivedGeometry.LinearColimit.DiagramCycle
import Canon.Lemmas.DerivedGeometry.LinearColimit.FacelessClasses
import Canon.Lemmas.DerivedGeometry.LinearColimit.NormalisedClasses

/-!
# The simplicial module of a diagram and the forms with values in its complex

Over a field of characteristic zero the cycle of an element is a map from the simplicial module of
a diagram to the cycles of degree zero of the forms with coefficients in the normalised complex.
It is injective and surjective on homotopy: a simplex without faces goes to the product of the top
form and its class.

* `DerivedGeometry.levelCyclesGroup N`: the simplicial group of cycles.
* `DerivedGeometry.diagramCycleMap p W`: the map, with
  `DerivedGeometry.isMooreEquivalence_diagramCycleMap`.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialObject

noncomputable section

namespace DerivedGeometry

open DGModule

section Group

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} (N : SemifreeModule R.obj)

theorem restrictModule_mem_cycles {d e : SimplexCategoryᵒᵖ} (θ : d ⟶ e)
    {x : (levelModule N d).carrier} (hx : x ∈ (levelModule N d).cycles 0) :
    restrictModule N θ x ∈ (levelModule N e).cycles 0 :=
  ⟨N.baseChangeMap_mem _ hx.1,
    (restrictLevel_d θ x).symm.trans ((congrArg _ hx.2).trans (map_zero _))⟩

/-- The cycles of degree zero of the forms with coefficients in a module. -/
def levelCyclesGroup : SimplicialObject AddCommGrpCat.{u} where
  obj d := AddCommGrpCat.of ((levelModule N d).cycles 0)
  map θ := AddCommGrpCat.ofHom (AddMonoidHom.mk'
    (fun x => ⟨restrictModule N θ x.1, restrictModule_mem_cycles N θ x.2⟩)
    fun x y => Subtype.ext (map_add (restrictModule N θ) x.1 y.1))
  map_id d := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x => Subtype.ext <| by
    change N.baseChangeMap _ _ ((tensorForms R).map (𝟙 d)).hom x.1 = x.1
    rw [(tensorForms R).map_id]
    exact SemifreeModule.baseChangeMap_id _ _
  map_comp θ θ' := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x => Subtype.ext <|
    (restrictModule_restrictModule θ θ' x.1).symm

theorem hasNoFaces_levelCyclesGroup_iff {n : ℕ} (x : (levelModule N (op ⦋n⦌)).cycles 0) :
    HasNoFaces (A := levelCyclesGroup N) (n := n) x ↔ x.1 ∈ facelessSubmodule N n := by
  cases n with
  | zero => exact ⟨fun _ => trivial, fun _ => trivial⟩
  | succ n => exact ⟨fun h j => congrArg Subtype.val (h j), fun h j => Subtype.ext (h j)⟩

variable [Algebra ℚ k]

/-- A null cycle without faces is the boundary of an element without faces. -/
theorem exists_faceless_of_isMooreNull {n : ℕ} {x : (levelModule N (op ⦋n⦌)).cycles 0}
    (h : IsMooreNull (A := levelCyclesGroup N) (n := n) x) :
    ∃ v ∈ (levelModule N (op ⦋n⦌)).deg 1, v ∈ facelessSubmodule N n ∧
      (levelModule N (op ⦋n⦌)).d v = x.1 := by
  obtain ⟨y, hy₀, hy⟩ := h
  let y' : (levelModule N (op ⦋n + 1⦌)).cycles 0 := y
  obtain ⟨V, hV, hdV, hV₀⟩ := exists_horn_primitive_zero N y'.2.1
    (fun q hq => congrArg Subtype.val (hy q hq)) y'.2.2
  have hV' : V ∈ (levelModule N (op ⦋n + 1⦌)).deg 1 := by simpa using hV
  refine ⟨_, N.baseChangeMap_mem _ hV', face_zero_mem_faceless N hV₀, ?_⟩
  exact (restrictLevel_d _ V).symm.trans ((congrArg _ hdV).trans (congrArg Subtype.val hy₀))

omit [Algebra ℚ k] in
/-- The boundary of an element without faces is null. -/
theorem isMooreNull_of_eq_d {n : ℕ} {x : (levelModule N (op ⦋n⦌)).cycles 0}
    {v : (levelModule N (op ⦋n⦌)).carrier} (hv : v ∈ (levelModule N (op ⦋n⦌)).deg 1)
    (hvf : v ∈ facelessSubmodule N n) (e : x.1 = (levelModule N (op ⦋n⦌)).d v) :
    IsMooreNull (A := levelCyclesGroup N) (n := n) x := by
  obtain ⟨V, hV, hV₀, hV₁⟩ := exists_faceZero_preimage hv hvf
  refine ⟨(⟨(levelModule N (op ⦋n + 1⦌)).d V, by simpa using (levelModule N _).d_mem hV,
    (levelModule N (op ⦋n + 1⦌)).d_d V⟩ : (levelModule N (op ⦋n + 1⦌)).cycles 0), Subtype.ext ?_,
    fun j hj => Subtype.ext ?_⟩
  · exact (restrictLevel_d _ V).trans ((congrArg _ hV₀).trans e.symm)
  · exact (restrictLevel_d _ V).trans ((congrArg _ (hV₁ j hj)).trans (map_zero _))

end Group

variable {𝔄 : Type} [Category.{u} 𝔄] {K : SSet.{u}} (p : K ⟶ nerve 𝔄) {k : Type u} [Field k]
  (W : 𝔄 ⥤ ModuleCat.{u} k)

/-- The cycle of an element, as a map of simplicial groups. -/
def diagramCycleMap : diagramModuleGroup p W ⟶ levelCyclesGroup (diagramComplex p W) where
  app d := AddCommGrpCat.ofHom (AddMonoidHom.mk'
    (fun a => (⟨diagramCycle p W d a, diagramCycle_mem p W d a, d_diagramCycle p W d a⟩ :
      (levelModule (diagramComplex p W) d).cycles 0))
    fun a b => Subtype.ext (map_add (diagramCycle p W d) a b))
  naturality _ _ θ := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun a => Subtype.ext
    (restrictModule_diagramCycle p W θ a).symm

theorem diagramComplexIncl_injective (n : ℕ) : Function.Injective (diagramComplexIncl p W n) :=
  Finsupp.mapDomain_injective fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.1 h).2

/-- The elements of degree `n` of the complex are the combinations of the `n`-simplices. -/
theorem exists_diagramComplexIncl_eq {n : ℕ} {z : (diagramComplex p W).toDGModule.carrier}
    (hz : z ∈ (diagramComplex p W).toDGModule.deg n) : ∃ z', diagramComplexIncl p W n z' = z := by
  let z₀ : DiagramGenerator p W →₀ k := z
  have hinj : Function.Injective (diagramGenerator p W n) :=
    fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.1 h).2
  refine ⟨z₀.comapDomain (diagramGenerator p W n) hinj.injOn,
    Finsupp.mapDomain_comapDomain _ hinj z₀ fun g hg => ?_⟩
  obtain ⟨m, j⟩ := g
  rcases eq_or_ne m n with rfl | hm
  · exact ⟨j, rfl⟩
  · refine absurd (eq_zero_of_mem_groundDeg k ?_ (hz ⟨m, j⟩)) (Finsupp.mem_support_iff.1 hg)
    show (n : ℤ) - (m : ℤ) ≠ 0
    omega

theorem chainSign_mul_self (n : ℕ) : chainSign n * chainSign n = 1 := by
  rw [chainSign, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩]

/-- The cycle of a simplex without faces is the product of the top form and its class. -/
theorem diagramCycle_of_hasNoFaces {n : ℕ} {a : DiagramBasis p W (op ⦋n⦌) →₀ k}
    (ha : HasNoFaces (A := diagramModuleGroup p W) (n := n) a) :
    diagramCycle p W (op ⦋n⦌) a = formTimes (diagramComplex p W) (d := op ⦋n⦌) (topWhitney k n)
      (chainSign n • diagramComplexIncl p W n (diagramProj p W n a)) := by
  rw [diagramCycle_eq_sum p W (d := op ⦋n⦌) (Nat.lt_succ_self n), Finset.sum_range_succ,
    Finset.sum_eq_zero (fun l hl => ?_), zero_add, cyclePart_apply, map_zsmul]
  · let I₀ : SimplexFace n n := (OrderIso.refl _).toOrderEmbedding
    have hI : ∀ I : SimplexFace n n, I = I₀ := fun I => OrderEmbedding.range_inj.1 (by
      rw [(Finite.injective_iff_surjective.1 I.injective).range_eq,
        (Finite.injective_iff_surjective.1 I₀.injective).range_eq])
    rw [Finset.sum_eq_single_of_mem I₀ (Finset.mem_univ _) fun I _ h => absurd (hI I) h]
    refine congrArg (chainSign n • ·) (congrArg
      (formTimes (diagramComplex p W) (d := op ⦋n⦌) (topWhitney k n)) ?_)
    show diagramComplexIncl p W n (diagramProj p W n (diagramModuleMap p W (𝟙 _) a)) = _
    exact congrArg (fun b => diagramComplexIncl p W n (diagramProj p W n b))
      (LinearMap.congr_fun
        (congrArg ModuleCat.Hom.hom ((diagramModuleChains p W).map_id (op ⦋n⦌))) a)
  · rw [cyclePart_apply, Finset.sum_eq_zero fun I _ => ?_, smul_zero]
    refine (congrArg (formTimes (diagramComplex p W) (d := op ⦋n⦌) _) ?_).trans (map_zero _)
    rw [Finset.mem_range] at hl
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨j, θ, hθ⟩ := SimplexCategory.eq_comp_δ_of_not_surjective
      (SimplexCategory.mkHom I.toOrderHom) (fun hs => by
        have h := Fintype.card_le_of_surjective _ hs
        simp only [Fintype.card_fin, SimplexCategory.len_mk] at h
        omega)
    rw [show (faceOperator I : (op ⦋m + 1⦌ : SimplexCategoryᵒᵖ) ⟶ op ⦋l⦌) =
      (SimplexCategory.δ j).op ≫ θ.op from congrArg Quiver.Hom.op hθ, ← faceElement_comp,
      show diagramModuleMap p W (SimplexCategory.δ j).op a = 0 from ha j, map_zero]

/-- **The simplicial module of a diagram has the homotopy of the cycles of its complex.** -/
theorem isMooreEquivalence_diagramCycleMap [CharZero k] :
    IsMooreEquivalence (diagramCycleMap p W) where
  injective n a ha h := by
    obtain ⟨v, hv, hvf, hdv⟩ := exists_faceless_of_isMooreNull (diagramComplex p W) h
    let z := chainSign n • diagramComplexIncl p W n (diagramProj p W n a)
    have hz : z ∈ (diagramComplex p W).toDGModule.deg n :=
      AddSubgroup.zsmul_mem _ (diagramComplexIncl_mem p W n _) _
    have hdz : (diagramComplex p W).toDGModule.d z = 0 := by
      rw [map_zsmul]
      cases n with
      | zero => rw [d_diagramComplexIncl_zero, smul_zero]
      | succ m =>
        rw [d_diagramComplexIncl, diagramCellD_proj_of_hasNoFaces p W ha, map_zero, smul_zero]
    obtain ⟨w, hw, hdw⟩ := exists_primitive_of_topWhitney (diagramComplex p W) n hz hdz
      (v := v) (by simpa using hv) hvf (hdv.trans (diagramCycle_of_hasNoFaces p W ha))
    obtain ⟨w', rfl⟩ := exists_diagramComplexIncl_eq p W (n := n + 1) (by simpa using hw)
    obtain ⟨b, hb₀, hb⟩ := exists_face_zero_of_proj p W ha (chainSign n • w')
      (diagramComplexIncl_injective p W n (by
        rw [map_zsmul, map_zsmul, ← d_diagramComplexIncl]
        refine (congrArg (chainSign n • ·) hdw).trans ?_
        rw [smul_smul, chainSign_mul_self, one_smul]))
    exact ⟨b, hb₀, hb⟩
  surjective n g hg := by
    let g' : (levelModule (diagramComplex p W) (op ⦋n⦌)).cycles 0 := g
    obtain ⟨z, hz, hdz, v, hv, hvf, e⟩ := exists_topWhitney_add_boundary (diagramComplex p W) n
      ((hasNoFaces_levelCyclesGroup_iff _ g').1 hg) g'.2.1 g'.2.2
    obtain ⟨z', rfl⟩ := exists_diagramComplexIncl_eq p W (n := n) (by simpa using hz)
    obtain ⟨a, ha, hpa⟩ : ∃ a : DiagramBasis p W (op ⦋n⦌) →₀ k,
        HasNoFaces (A := diagramModuleGroup p W) (n := n) a ∧
          diagramProj p W n a = chainSign n • z' := by
      cases n with
      | zero =>
        exact ⟨diagramSect p W 0 _, trivial,
          LinearMap.congr_fun (diagramProj_diagramSect p W 0) _⟩
      | succ m =>
        refine exists_hasNoFaces_proj p W _ ?_
        rw [d_diagramComplexIncl] at hdz
        rw [map_zsmul, show diagramCellD p W m z' = 0 from
          diagramComplexIncl_injective p W m (hdz.trans (map_zero _).symm), smul_zero]
    refine ⟨a, ha, isMooreNull_of_eq_d (diagramComplex p W) (by simpa using hv) hvf ?_⟩
    show g'.1 - diagramCycle p W (op ⦋n⦌) a = _
    rw [diagramCycle_of_hasNoFaces p W ha, hpa, map_zsmul (diagramComplexIncl p W n), smul_smul,
      chainSign_mul_self, one_smul]
    exact sub_eq_iff_eq_add'.2 e

end DerivedGeometry
