import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.Device.Part

/-!
# Adjunction cells in the part on a closed set of 1-morphisms

An adjunction cell of 1-morphisms lies in the part when both adjoints do, and one of 2-morphisms
when one of them does, the part being full there. So the part has adjoints for 2-morphisms when
the 2-morphisms between members of the set have them in the whole space, and a member with
adjunction cells whose other edges are again members is adjointable in the part.

## Main definitions and results

* `FusionFieldTheory.Dualizable.HasAdjointsIn`: sets of classes closed under taking adjoints.
* `FusionFieldTheory.Dualizable.mem_range_of_isAdjunctionCell`
* `FusionFieldTheory.Dualizable.isAdjointable_of_hasAdjointsIn`
* `FusionFieldTheory.Dualizable.admitsAdjointCells_two`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow.DualLink
open CobordismLow.DimensionTwo.DualPart (IsAdjointable π₀_triangleOf_eq ContainsArrows
  ContainsTriangles isAdjunctionCell_of_componentInclusion injective_mapπ₀_of_componentInclusion
  admitsAdjointCells_of_componentInclusion)

namespace FusionFieldTheory.Dualizable

/-- The classes in the set have both adjoints in it, up to paths. -/
def HasAdjointsIn (Y : SimplicialObject (SimplicialObject SSet.{0}))
    (S : Set (SSet.π₀ ((Y _⦋1⦌) _⦋0⦌))) : Prop :=
  ∀ c ∈ S,
    (∃ ω : levelPoint Y 4, AdmitsAdjoints.IsAdjunctionCell Y ω ∧
      SSet.π₀.mk (edgeOf Y ω 1 2) = c ∧ SSet.π₀.mk (edgeOf Y ω 2 3) ∈ S) ∧
    ∃ ω : levelPoint Y 4, AdmitsAdjoints.IsAdjunctionCell Y ω ∧
      SSet.π₀.mk (edgeOf Y ω 2 3) = c ∧ SSet.π₀.mk (edgeOf Y ω 1 2) ∈ S

/-- Every vertex of an adjunction cell is, up to paths, an end of either adjoint. -/
theorem exists_π₀_vertex_eq {Y : SimplicialObject (SimplicialObject SSet.{0})}
    (hrows : ∀ a, IsSegalSpace (Y.obj a)) (hc : IsCompleteSegalSpace (Y _⦋2⦌))
    {z : levelPoint Y 4} (hz : AdmitsAdjoints.IsAdjunctionCell Y z) {p q : Fin 5}
    (hcase : p = 1 ∧ q = 2 ∨ p = 2 ∧ q = 3) (r : Fin 5) :
    ∃ i : Fin 2, SSet.π₀.mk (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ r) z) =
      SSet.π₀.mk (levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (edgeOf Y z p q)) := by
  let v : Fin 5 → SSet.π₀ ((Y _⦋0⦌) _⦋0⦌) := fun s =>
    SSet.π₀.mk (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ s) z)
  have tri : ∀ i : Fin 3, v (![0, 1, 2] i) = v (![2, 3, 4] i) := fun i => by
    have h : SSet.π₀.mk (levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ i) (triangleOf Y z 0 1 2)) =
        SSet.π₀.mk (levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ i) (triangleOf Y z 2 3 4)) :=
      IsMarked.π₀_levelMap_eq _ (π₀_triangleOf_eq hrows hc hz)
    refine ((congrArg SSet.π₀.mk (IsPinned.levelMap_levelMap ?_ z)).symm.trans h).trans
      (congrArg SSet.π₀.mk (IsPinned.levelMap_levelMap ?_ z)) <;> fin_cases i <;> decide
  have ends : ∀ i : Fin 2,
      SSet.π₀.mk (levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (edgeOf Y z p q)) =
        v (![p, q] i) := fun i => by
    refine congrArg SSet.π₀.mk (IsPinned.levelMap_levelMap ?_ z)
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases i <;> decide
  have e₀ : v 0 = v 2 := tri 0
  have e₁ : v 1 = v 3 := tri 1
  have e₂ : v 2 = v 4 := tri 2
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact match r with
    | ⟨0, _⟩ => ⟨1, e₀.trans (ends 1).symm⟩
    | ⟨1, _⟩ => ⟨0, (ends 0).symm⟩
    | ⟨2, _⟩ => ⟨1, (ends 1).symm⟩
    | ⟨3, _⟩ => ⟨0, e₁.symm.trans (ends 0).symm⟩
    | ⟨4, _⟩ => ⟨1, e₂.symm.trans (ends 1).symm⟩
  · exact match r with
    | ⟨0, _⟩ => ⟨0, e₀.trans (ends 0).symm⟩
    | ⟨1, _⟩ => ⟨1, e₁.trans (ends 1).symm⟩
    | ⟨2, _⟩ => ⟨0, (ends 0).symm⟩
    | ⟨3, _⟩ => ⟨1, (ends 1).symm⟩
    | ⟨4, _⟩ => ⟨0, e₂.symm.trans (ends 0).symm⟩

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hA : IsSymmetricMonoidalComplete A)

include hA in
/-- The rows of the cells are Segal spaces. -/
theorem isSegalSpace_cells_row (m : SegalGamma) {j : ℕ} (hj : j < 3) (a : SimplexCategoryᵒᵖ) :
    IsSegalSpace (((A.obj m).cells j).obj a) :=
  (hA.2 m).1.1.isSegalSpace_cells_row hj a

include hA in
/-- The columns of the cells are Segal spaces. -/
theorem isSegalSpace_cells_column (m : SegalGamma) {j : ℕ} (hj₀ : 0 < j) (hj : j < 3)
    (b : SimplexCategoryᵒᵖ) :
    IsSegalSpace ((A.obj m).cells j ⋙ (evaluation _ _).obj b) :=
  (hA.2 m).1.1.isSegalSpace_cells_column hj₀ hj b

include hA in
/-- The rows of the cells are complete. -/
theorem isCompleteSegalSpace_cells_row (m : SegalGamma) {j : ℕ} (hj : j < 3)
    (a : SimplexCategoryᵒᵖ) : IsCompleteSegalSpace (((A.obj m).cells j).obj a) := by
  have h : IsCompleteSegalSpace
      ((Prod.sectR a.unop SimplexCategory ⋙ cellIndexFunctor j 3).op ⋙ A.obj m) := by
    rw [sectR_comp_cellIndexFunctor hj a.unop]
    have := (hA.2 m).2.2 ⟨j, hj⟩ ((cellIndexFunctor j 3).obj (a.unop, ⦋0⦌))
    rwa [show zeroAfter (⟨j, hj⟩ : Fin 3) ((cellIndexFunctor j 3).obj (a.unop, ⦋0⦌)) =
      (cellIndexFunctor j 3).obj (a.unop, ⦋0⦌) from funext fun i => by
        simp only [zeroAfter, Fin.lt_def]
        split
        · simp only [cellIndexFunctor, Functor.pi'_obj]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          rfl
        · rfl] at this
  exact h

variable {F : Set (EdgeClasses A)}

/-- An edge of a level of the first cells that is an identity has the class of an identity at a
member, when the step it lies on is a member. -/
theorem edgeClass_const_mem (hF : IsClosedEdges F) {K : Fin 3 → SimplexCategory}
    (s : edgeIndex ⟶ K) (i : Fin 2) (z : ((A.obj (1 : ℕ)).obj (op K)) _⦋0⦌)
    (hs : edgeClass (𝟙 _) s z ∈ F) :
    edgeClass (𝟙 _) ((toZero edgeIndex ≫ endVertex i) ≫ s) z ∈ F := by
  rw [← edgeClass_map, edgeClass_toZero]
  convert hF.ident _ hs i using 2
  refine (congrArg SSet.π₀.mk ?_).trans (SSet.mapπ₀_mk _ _).symm
  rw [A.map_id]
  rfl

/-- A cell of 1-morphisms whose steps are in the set has all its classes in it. -/
theorem hasEdgesIn_steps (hF : IsClosedEdges F) {N : ℕ}
    (ω : levelPoint ((A.obj (1 : ℕ)).cells 1) (N + 1)) (h : ∀ i : Fin (N + 1), SSet.π₀.mk (edgeOf _ ω i.castSucc i.succ) ∈ F) :
    HasEdgesIn F (1 : ℕ) (op ((cellIndexFunctor 1 3).obj (⦋N + 1⦌, ⦋0⦌))) ω := by
  intro g v
  refine hF.mem_of_segalMorphism v ω (fun β => ?_) g
  rw [show SegalGamma.segalMorphism 1 β = 𝟙 _ from SegalGamma.hom_ext (by decide +revert)]
  let K := (cellIndexFunctor 1 3).obj (⦋N + 1⦌, ⦋0⦌)
  have step : ∀ i : Fin (N + 1), edgeClass (𝟙 _) (withFirst (K := K)
      (SimplexCategory.mkOfLe (n := N + 1) i.castSucc i.succ i.castSucc_le_succ) v) ω ∈ F := fun i => by
    rw [show withFirst (K := K)
        (SimplexCategory.mkOfLe (n := N + 1) i.castSucc i.succ i.castSucc_le_succ) v =
          (cellIndexFunctor 1 3).map
            ((SimplexCategory.mkOfLe i.castSucc (i.castSucc ⊔ i.succ) le_sup_left, 𝟙 ⦋0⦌) :
              ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋N + 1⦌, ⦋0⦌)) from
      hom_three_ext (K := edgeIndex) (L := K)
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun r : Fin 2 =>
        match r with
        | 0 => rfl
        | 1 => (sup_of_le_right i.castSucc_le_succ).symm)))
        (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _) (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)]
    refine (congrArg (· ∈ F) (congrArg SSet.π₀.mk ?_)).mpr (h i)
    rw [A.map_id]
    rfl
  have step' : ∀ (a b : Fin (N + 2)) (hab : a ≤ b) (i : Fin (N + 1)), i.castSucc = a → i.succ = b →
      edgeClass (𝟙 _) (withFirst (K := K) (SimplexCategory.mkOfLe a b hab) v) ω ∈ F := by
    rintro _ _ _ i rfl rfl
    exact step i
  have const : ∀ a : Fin (N + 2),
      edgeClass (𝟙 _) (withFirst (K := K) (SimplexCategory.mkOfLe a a le_rfl) v) ω ∈ F := fun a => by
    obtain ⟨j, i, hji⟩ : ∃ (j : Fin (N + 1)) (i : Fin 2), ![j.castSucc, j.succ] i = a := by
      induction a using Fin.lastCases with
      | last => exact ⟨Fin.last N, 1, Fin.succ_last N⟩
      | cast j => exact ⟨j, 0, rfl⟩
    convert edgeClass_const_mem hF _ i ω (step j) using 2
    refine congrArg (fun u => edgeClass (𝟙 _) u ω) (hom_three_ext (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun r : Fin 2 => ?_))) (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _) (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _))
    have hr : (SimplexCategory.mkOfLe a a le_rfl).toOrderHom r = a := match r with
      | 0 => rfl
      | 1 => rfl
    refine hr.trans (hji.symm.trans ?_)
    match i with
    | 0 => rfl
    | 1 => rfl
  have key : ∀ (d : ℕ) (a b : Fin (N + 2)) (hab : a ≤ b), b.val = a.val + d →
      edgeClass (𝟙 _) (withFirst (K := K) (SimplexCategory.mkOfLe a b hab) v) ω ∈ F := by
    intro d
    induction d with
    | zero =>
      intro a b hab hd
      obtain rfl : b = a := Fin.ext (by omega)
      exact const _
    | succ d ih =>
      intro a b hab hd
      let c : Fin (N + 2) := ⟨a.val + d, by omega⟩
      refine edgeClass_mem_of_triangle (K := K) hF _ (b := c) (Fin.le_def.2 (Nat.le_add_right _ _))
        (Fin.le_def.2 (by simp [c]; omega)) v ω (ih a c _ rfl) ?_
      exact step' _ _ _ ⟨a.val + d, by omega⟩ rfl (Fin.ext hd.symm)
  let θ : ⦋1⦌ ⟶ ⦋N + 1⦌ := v 0
  have hab : (θ.toOrderHom 0 : Fin (N + 2)) ≤ θ.toOrderHom 1 := θ.toOrderHom.monotone (Fin.zero_le _)
  rw [show v = withFirst (K := K) (SimplexCategory.mkOfLe _ _ hab) v from
    hom_three_ext (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun r : Fin 2 =>
      match r with
      | 0 => rfl
      | 1 => rfl))) rfl rfl]
  exact key _ _ _ hab (Nat.add_sub_cancel' (Fin.le_def.1 hab)).symm

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {ι : D ⟶ A}
  (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
    ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔ HasEdgesIn F m K z)

include hι in
/-- The classes of 1-morphisms of the part are in the set. -/
theorem π₀_mapPoint_mem (f : levelPoint ((D.obj (1 : ℕ)).cells 1) 1) :
    SSet.π₀.mk (mapPoint (cellsMap 1 (ι.app (1 : ℕ))) f) ∈ F := by
  have h := ((hι (1 : ℕ) (op edgeIndex)).2 _).1 ⟨f, rfl⟩ (𝟙 _) (𝟙 _)
  rw [edgeClass, A.map_id, op_id, (A.obj (1 : ℕ)).map_id] at h
  exact h

include hA hι in
/-- An adjunction cell with both adjoints in the set lies in the part. -/
theorem mem_range_of_isAdjunctionCell (hF : IsClosedEdges F)
    {z : levelPoint ((A.obj (1 : ℕ)).cells 1) 4}
    (hz : AdmitsAdjoints.IsAdjunctionCell ((A.obj (1 : ℕ)).cells 1) z)
    (h₁ : SSet.π₀.mk (edgeOf _ z 1 2) ∈ F) (h₂ : SSet.π₀.mk (edgeOf _ z 2 3) ∈ F) :
    z ∈ Set.range (mapPoint (cellsMap 1 (ι.app (1 : ℕ)))) := by
  let Y := (A.obj (1 : ℕ)).cells 1
  have hT := π₀_triangleOf_eq (isSegalSpace_cells_row hA _ (by decide))
    (isCompleteSegalSpace_cells_row hA _ (by decide) _) hz
  have e₀ := π₀_mk_app_eq ((Y.δ (2 : Fin 3)).app (op ⦋0⦌)) hT
  have e₃ := π₀_mk_app_eq ((Y.δ (0 : Fin 3)).app (op ⦋0⦌)) hT
  rw [δ_two_triangleOf, δ_two_triangleOf] at e₀
  rw [δ_zero_triangleOf z (by decide) (by decide), δ_zero_triangleOf z (by decide) (by decide)]
    at e₃
  refine ((hι (1 : ℕ) _).2 z).2 (hasEdgesIn_steps hF z fun i => ?_)
  fin_cases i
  · exact e₀.symm ▸ h₂
  · exact h₁
  · exact h₂
  · exact e₃ ▸ h₁

include hι in
/-- In the first cells, points whose vertices in the second direction are in the part are in
it. -/
theorem cover_one (a : SimplexCategoryᵒᵖ) {l : ℕ}
    (z : ((((A.obj (1 : ℕ)).cells 1).obj a) _⦋l⦌) _⦋0⦌)
    (hz : ∀ w : Fin (l + 1), ((((A.obj (1 : ℕ)).cells 1).obj a).map
      (SimplexCategory.const ⦋0⦌ ⦋l⦌ w).op).app (op ⦋0⦌) z ∈
        Set.range (((cellsMap 1 (ι.app (1 : ℕ))).app a).app (op ⦋0⦌) |>.app (op ⦋0⦌))) :
    z ∈ Set.range (((cellsMap 1 (ι.app (1 : ℕ))).app a).app (op ⦋l⦌) |>.app (op ⦋0⦌)) := by
  refine ((hι _ _).2 z).2 (hasEdgesIn_of_cover z fun v => ?_)
  let w : ⦋0⦌ ⟶ ⦋l⦌ := v 1
  exact ⟨_, _, ((hι _ _).2 _).1 (hz (w.toOrderHom 0)), exists_edge_factor _ v fun j => match j with
    | ⟨0, _⟩ => ⟨v 0, Category.comp_id (v 0)⟩
    | ⟨1, _⟩ => ⟨𝟙 _, (Category.id_comp _).trans (SimplexCategory.eq_const_of_zero w).symm⟩
    | ⟨2, _⟩ => ⟨v 2, Category.comp_id (v 2)⟩⟩

include hA hι in
/-- A member of a set with adjoints in it is adjointable in the part. -/
theorem isAdjointable_of_hasAdjointsIn (hF : IsClosedEdges F) {G : Set (EdgeClasses A)}
    (hG : HasAdjointsIn ((A.obj (1 : ℕ)).cells 1) G) (hGF : G ⊆ F)
    {f : levelPoint ((D.obj (1 : ℕ)).cells 1) 1}
    (hf : SSet.π₀.mk (mapPoint (cellsMap 1 (ι.app (1 : ℕ))) f) ∈ G) :
    IsAdjointable ((D.obj (1 : ℕ)).cells 1) f := by
  let Y := (A.obj (1 : ℕ)).cells 1
  let ψ : (D.obj (1 : ℕ)).cells 1 ⟶ Y := cellsMap 1 (ι.app (1 : ℕ))
  have kA : ∀ a b, SSet.KanComplex ((Y.obj a).obj b) := fun a b => (hA.2 (1 : ℕ)).2.1 _
  have hψ : ∀ a b, IsComponentInclusion ((ψ.app a).app b) := fun a b => (hι _ _).1
  have harr : ∀ a, ContainsArrows (ψ.app a) := fun a e hs ht => cover_one hι a e fun w => by
    fin_cases w
    · exact hs
    · exact ht
  have htri : ∀ a, ContainsTriangles (ψ.app a) := fun a z hz => cover_one hι a z fun w => by
    have hw : ∀ v : Fin 3, ∃ (j : Fin 3) (c : Fin 2), j.succAbove c = v := by decide
    obtain ⟨j, c, hc⟩ := hw w
    obtain ⟨x, hx⟩ := hz j
    refine ⟨((((D.obj (1 : ℕ)).cells 1).obj a).map
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ c).op).app (op ⦋0⦌) x, ?_⟩
    rw [← NatTrans.comp_app_apply, (ψ.app a).naturality, NatTrans.comp_app_apply, hx,
      SimplicialObject.δ, ← NatTrans.comp_app_apply, ← CategoryTheory.Functor.map_comp, ← op_comp,
      SimplexCategory.const_comp]
    exact congrArg (fun r => ((Y.obj a).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ r).op).app
      (op ⦋0⦌) z) hc
  refine ⟨{f | SSet.π₀.mk (mapPoint ψ f) ∈ G}, hf, fun g hg => ?_⟩
  have key : ∀ {p q p' q' : Fin 5} {z : levelPoint Y 4},
      AdmitsAdjoints.IsAdjunctionCell Y z → z ∈ Set.range (mapPoint ψ) →
      SSet.π₀.mk (edgeOf Y z p q) = SSet.π₀.mk (mapPoint ψ g) →
      SSet.π₀.mk (edgeOf Y z p' q') ∈ G →
      ∃ ω, AdmitsAdjoints.IsAdjunctionCell ((D.obj (1 : ℕ)).cells 1) ω ∧
        SSet.π₀.mk (edgeOf _ ω p q) = SSet.π₀.mk g ∧
        SSet.π₀.mk (mapPoint ψ (edgeOf _ ω p' q')) ∈ G := by
    rintro p q p' q' _ hz ⟨ω, rfl⟩ e he
    refine ⟨ω, isAdjunctionCell_of_componentInclusion hψ kA harr htri hz, ?_, ?_⟩
    · have := kA (op ⦋1⦌) (op ⦋0⦌)
      refine injective_mapπ₀_of_componentInclusion (hψ (op ⦋1⦌) (op ⦋0⦌)) ?_
      rw [← π₀_mk_edgeOf_map ψ, SSet.mapπ₀_mk]
      exact e
    · exact (congrArg (fun t => SSet.π₀.mk t ∈ G) (edgeOf_map ψ ω p' q')).mp he
  obtain ⟨⟨z, hz, e, he⟩, ⟨z', hz', e', he'⟩⟩ := hG _ hg
  exact ⟨key hz (mem_range_of_isAdjunctionCell hA hι hF hz (e ▸ hGF hg) (hGF he)) e he,
    key hz' (mem_range_of_isAdjunctionCell hA hι hF hz' (hGF he') (e' ▸ hGF hg)) e' he'⟩

/-- An end of a 2-morphism, as an edge of its index. -/
abbrev twoEnd (i : Fin 2) : edgeIndex ⟶ (cellIndexFunctor 2 3).obj (⦋1⦌, ⦋0⦌) := fun j =>
  match j with
  | ⟨0, _⟩ => 𝟙 _
  | ⟨1, _⟩ => SimplexCategory.const ⦋0⦌ ⦋1⦌ i
  | ⟨2, _⟩ => 𝟙 _

include hA hι in
/-- The part has adjoints for 2-morphisms when the 2-morphisms between members of the set have
them. -/
theorem admitsAdjointCells_two
    (h2 : ∀ f : levelPoint ((A.obj (1 : ℕ)).cells 2) 1,
      (∀ i, edgeClass (𝟙 _) (twoEnd i) f ∈ F) → HasAdjointCells ((A.obj (1 : ℕ)).cells 2) f) :
    AdmitsAdjointCells ((D.obj (1 : ℕ)).cells 2) := by
  let Y := (A.obj (1 : ℕ)).cells 2
  let ψ : (D.obj (1 : ℕ)).cells 2 ⟶ Y := cellsMap 2 (ι.app (1 : ℕ))
  refine admitsAdjointCells_of_componentInclusion (ψ := ψ) (fun _ _ => (hι _ _).1)
    (fun _ _ => (hA.2 (1 : ℕ)).2.1 _) (fun a l z hz => ?_) fun f => ?_
  · refine ((hι _ _).2 z).2 (hasEdgesIn_of_cover z fun v => ?_)
    let w : ⦋0⦌ ⟶ ⦋l⦌ := v 2
    exact ⟨_, _, ((hι _ _).2 _).1 (hz (w.toOrderHom 0)), exists_edge_factor _ v fun j =>
      match j with
      | ⟨0, _⟩ => ⟨v 0, Category.comp_id (v 0)⟩
      | ⟨1, _⟩ => ⟨v 1, Category.comp_id (v 1)⟩
      | ⟨2, _⟩ => ⟨𝟙 _, (Category.id_comp _).trans (SimplexCategory.eq_const_of_zero w).symm⟩⟩
  have hf := ((hι (1 : ℕ) _).2 (mapPoint ψ f)).1 ⟨f, rfl⟩
  have mem : ∀ {z : levelPoint Y 4}, AdmitsAdjoints.IsAdjunctionCell Y z → ∀ {p q : Fin 5},
      p = 1 ∧ q = 2 ∨ p = 2 ∧ q = 3 →
      SSet.π₀.mk (edgeOf Y z p q) = SSet.π₀.mk (mapPoint ψ f) →
      z ∈ Set.range (mapPoint ψ) := by
    intro z hz p q hcase e
    refine ((hι (1 : ℕ) _).2 z).2 fun g v => ?_
    let w : ⦋0⦌ ⟶ ⦋4⦌ := v 1
    obtain ⟨v', hv'⟩ := exists_edge_factor ((cellIndexFunctor 2 3).map
      ((SimplexCategory.const ⦋0⦌ ⦋4⦌ (w.toOrderHom 0), 𝟙 ⦋0⦌) :
        ((⦋0⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋4⦌, ⦋0⦌))) v fun j => match j with
      | ⟨0, _⟩ => ⟨v 0, Category.comp_id (v 0)⟩
      | ⟨1, _⟩ => ⟨𝟙 _, (Category.id_comp _).trans (SimplexCategory.eq_const_of_zero w).symm⟩
      | ⟨2, _⟩ => ⟨v 2, Category.comp_id (v 2)⟩
    obtain ⟨i, hi⟩ := exists_π₀_vertex_eq (isSegalSpace_cells_row hA _ (by decide))
      (isCompleteSegalSpace_cells_row hA _ (by decide) _) hz hcase (w.toOrderHom 0)
    have same : edgeClass g v z = edgeClass g (v' ≫ (cellIndexFunctor 2 3).map
        ((SimplexCategory.const ⦋0⦌ ⦋1⦌ i, 𝟙 ⦋0⦌) :
          ((⦋0⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋1⦌, ⦋0⦌))) (mapPoint ψ f) :=
      (congrArg (fun u => edgeClass g u z) hv'.symm).trans ((edgeClass_map g v' _ z).symm.trans
        ((edgeClass_congr g v' (hi.trans (IsMarked.π₀_levelMap_eq
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) e))).trans (edgeClass_map g v' _ _)))
    exact same ▸ hf g _
  obtain ⟨⟨z, hz, e⟩, ⟨z', hz', e'⟩⟩ := h2 (mapPoint ψ f) fun i => hf (𝟙 _) (twoEnd i)
  exact ⟨⟨z, hz, e, mem hz (.inl ⟨rfl, rfl⟩) e⟩, ⟨z', hz', e', mem hz' (.inr ⟨rfl, rfl⟩) e'⟩⟩

end FusionFieldTheory.Dualizable
