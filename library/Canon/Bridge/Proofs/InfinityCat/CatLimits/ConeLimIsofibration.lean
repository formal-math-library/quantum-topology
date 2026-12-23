import Canon.Bridge.Proofs.InfinityCat.CatLimits.ConeCylinder
import Canon.Bridge.Proofs.InfinityCat.CatLimits.RelativeLifts

/-!
# Invertible edges and isofibrations of cones

An edge of the simplicial set of cones over a diagram of infinity-categories is invertible as
soon as its values at the vertices of the stages are, and the restriction of cones to a
simplicial subset of the shape is an isofibration.

## Main definitions and results

* `InfinityCat.IsInvertibleAtVertices`: invertibility at the vertices of the stages.
* `InfinityCat.isInvertibleEdge_coneLim_iff`: invertible edges are detected there.
* `InfinityCat.isIsofibration_coneRestrict`: restriction of cones is an isofibration.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet CoherentNerve

open SSet.Truncated (HomotopyCategory₂)

namespace InfinityCat

variable {K : SSet.{u}} {p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}}

/-- An edge of the simplicial set of cones is invertible at the vertices of the stages when its
values there are invertible. -/
def IsInvertibleAtVertices (e : (coneLim p) _⦋1⦌) : Prop :=
  ∀ (m : SimplexCategoryᵒᵖ) (σ : K.obj m) (j : Idx.{u} m) (v : (BotStages m j) _⦋0⦌),
    ((simplexValue p σ).obj ⟨j⟩).carrier.IsInvertibleEdge ((e : ConeData p _).leg σ j
      ((BotStages m j).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v) (topSimplex (op ⦋1⦌)))

variable (p) in
/-- The evaluation of cones at a vertex of the stages. -/
noncomputable def coneEvalAt {m : SimplexCategoryᵒᵖ} (σ : K.obj m) (j : Idx.{u} m)
    (v : (BotStages m j) _⦋0⦌) : coneLim p ⟶ ((simplexValue p σ).obj ⟨j⟩).carrier where
  app d := ↾fun x => (coneUniv p).leg σ j
    ((BotStages m j).map (SimplexCategory.const d.unop ⦋0⦌ 0).op v) x
  naturality d d' θ := by
    ext x
    refine Eq.trans ?_ ((coneUniv p).leg_map σ j θ _ x)
    refine congrArg (fun w => (coneUniv p).leg σ j w ((coneLim p).map θ x)) ?_
    refine Eq.trans ?_ (Functor.map_comp_apply (BotStages m j) _ θ v)
    exact congrArg (fun φ => (BotStages m j).map φ v)
      (Quiver.Hom.unop_inj (Subsingleton.elim _ _))

/-- Invertible edges of cones are invertible at the vertices of the stages. -/
theorem isInvertibleAtVertices_of_isInvertibleEdge {e : (coneLim p) _⦋1⦌}
    (he : (coneLim p).IsInvertibleEdge e) : IsInvertibleAtVertices e := fun _ σ j v =>
  isEquivalenceEdge_mk'_app he (coneEvalAt p σ j v)

variable {T : SSet.{u}}

/-- Relatively to a simplicial subset of the shape, a map into cones on the initial end and on
the cylinder over a simplicial subset of the base extends to the cylinder, with vertical edges
invertible at the vertices of the stages. -/
theorem exists_coneLim_cylinder_lift {L : SSet.{u}} (q : L ⟶ K) (S : L.Subcomplex)
    (T₀ : T.Subcomplex)
    (F₀ : (Subcomplex.unionProd initialEnd T₀ : SSet.{u}) ⟶ coneLim (pullDiagram p q))
    (G : (Δ[1] : SSet.{u}) ⊗ T ⟶ coneLim (pullDiagram p (S.ι ≫ q)))
    (w : (Subcomplex.unionProd initialEnd T₀).ι ≫ G = F₀ ≫ coneRestrict p S.ι q)
    (hF₀ : ∀ (t : T _⦋0⦌) (ht : t ∈ T₀.obj (op ⦋0⦌)),
      IsInvertibleAtVertices (F₀.app (op ⦋1⦌)
        ⟨verticalEdge t, (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (T₀.map _ ht))⟩))
    (hG : ∀ t : T _⦋0⦌, IsInvertibleAtVertices (G.app (op ⦋1⦌) (verticalEdge t))) :
    ∃ F : (Δ[1] : SSet.{u}) ⊗ T ⟶ coneLim (pullDiagram p q),
      (Subcomplex.unionProd initialEnd T₀).ι ≫ F = F₀ ∧ F ≫ coneRestrict p S.ι q = G ∧
        ∀ t : T _⦋0⦌, IsInvertibleAtVertices (F.app (op ⦋1⦌) (verticalEdge t)) := by
  obtain ⟨c, h₁, h₂, h₃⟩ := exists_cone_lift_with (extendsOverCellsWith_cylinder T₀) q S
    (coneLimEquiv _ G) (coneLimEquiv _ F₀) (congrArg (coneLimEquiv _) w)
    (fun e σ j v t => hG t e σ j v) fun e σ j v t ht => hF₀ t ht e σ j v
  obtain ⟨F, rfl⟩ := (coneLimEquiv _).surjective c
  exact ⟨F, (coneLimEquiv _).injective h₂, (coneLimEquiv _).injective h₁,
    fun t e σ j v => h₃ e σ j v t⟩

/-- A map into cones on the initial end and on the cylinder over a simplicial subset of the base
extends to the cylinder, with vertical edges invertible at the vertices of the stages. -/
theorem exists_coneLim_cylinder_extension (T₀ : T.Subcomplex)
    (F₀ : (Subcomplex.unionProd initialEnd T₀ : SSet.{u}) ⟶ coneLim p)
    (hF₀ : ∀ (t : T _⦋0⦌) (ht : t ∈ T₀.obj (op ⦋0⦌)),
      IsInvertibleAtVertices (F₀.app (op ⦋1⦌)
        ⟨verticalEdge t, (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (T₀.map _ ht))⟩)) :
    ∃ F : (Δ[1] : SSet.{u}) ⊗ T ⟶ coneLim p,
      (Subcomplex.unionProd initialEnd T₀).ι ≫ F = F₀ ∧
        ∀ t : T _⦋0⦌, IsInvertibleAtVertices (F.app (op ⦋1⦌) (verticalEdge t)) := by
  let N := coneLimEquiv _ F₀
  let N' : ConeData (pullDiagram p (𝟙 K)) (Subcomplex.unionProd initialEnd T₀ : SSet.{u}) :=
    { leg := N.leg
      leg_map := N.leg_map
      leg_comp := N.leg_comp
      leg_push := N.leg_push
      leg_mem_core := N.leg_mem_core }
  let M₀ : ConeData (pullDiagram p ((⊥ : K.Subcomplex).ι ≫ 𝟙 K)) ((Δ[1] : SSet.{u}) ⊗ T) :=
    { leg := fun σ => σ.2.elim
      leg_map := fun σ => σ.2.elim
      leg_comp := fun σ => σ.2.elim
      leg_push := fun _ σ => σ.2.elim
      leg_mem_core := fun σ => σ.2.elim }
  obtain ⟨R, -, hR, hR'⟩ := exists_cone_lift_with (extendsOverCellsWith_cylinder T₀) (𝟙 K) ⊥
    M₀ N' (ConeData.ext (funext fun e => funext fun σ => σ.2.elim)) (fun e σ => σ.2.elim)
    fun e σ j v t ht => hF₀ t ht e σ j v
  let R' : ConeData p ((Δ[1] : SSet.{u}) ⊗ T) :=
    { leg := R.leg
      leg_map := R.leg_map
      leg_comp := R.leg_comp
      leg_push := R.leg_push
      leg_mem_core := R.leg_mem_core }
  obtain ⟨F, hF⟩ := (coneLimEquiv _).surjective R'
  refine ⟨F, (coneLimEquiv _).injective ?_, fun t e σ j v => ?_⟩
  · rw [coneLimEquiv_comp, hF]
    refine ConeData.ext ?_
    funext e σ j d v t
    exact congrArg (fun c : ConeData _ (Subcomplex.unionProd initialEnd T₀ : SSet.{u}) =>
      c.leg σ j v t) hR
  · change SSet.IsInvertibleEdge _ ((coneLimEquiv _ F).leg σ j _ (verticalEdge t))
    rw [hF]
    exact hR' e σ j v t

/-- The two ends of the interval, as a simplicial subset. -/
abbrev bothEnds : (Δ[1] : SSet.{u}).Subcomplex :=
  initialEnd ⊔ Subcomplex.ofSimplex (stdSimplex.obj₀Equiv.symm (1 : Fin 2))

/-- A simplex of an end of the interval takes one value. -/
theorem asOrderHom_eq_of_mem_bothEnds {d : SimplexCategoryᵒᵖ} {t : (Δ[1] : SSet.{u}).obj d}
    (h : t ∈ bothEnds.obj d) (k l : Fin (d.unop.len + 1)) :
    stdSimplex.asOrderHom t k = stdSimplex.asOrderHom t l := by
  rcases h with h | h <;> obtain ⟨θ, rfl⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 h <;> rfl

/-- A simplex of the initial end takes the value zero. -/
theorem asOrderHom_eq_zero_of_mem_initialEnd {d : SimplexCategoryᵒᵖ}
    {t : (Δ[1] : SSet.{u}).obj d} (h : t ∈ initialEnd.obj d) (k : Fin (d.unop.len + 1)) :
    stdSimplex.asOrderHom t k = 0 := by
  obtain ⟨θ, rfl⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 h
  rfl

/-- A value is monotone in the branch taken at zero. -/
theorem ite_le_ite_of_le {P : Prop} [Decidable P] (c : Fin 2) {a b : Fin 2} (h : a ≤ b) :
    (if P then a else c) ≤ if P then b else c := by
  split_ifs
  exacts [h, le_rfl]

/-- A branch at zero that takes the value zero is zero. -/
theorem ite_eq_zero {P : Prop} [Decidable P] {a : Fin 2} (h : a = 0) :
    (if P then a else 0) = 0 := by
  simp [h]

/-- The map to the interval on three sides of the square that takes the value one at the corner
`(1, 0)` only. -/
def cornerMap : (Subcomplex.unionProd initialEnd.{u} bothEnds : SSet.{u}) ⟶ Δ[1] where
  app d := ↾fun a => stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    { toFun := fun k => if stdSimplex.asOrderHom a.1.2 k = 0 then stdSimplex.asOrderHom a.1.1 k
        else 0
      monotone' := fun k l hkl => by
        rcases (Subcomplex.mem_unionProd_iff _ _ _).1 a.2 with h | h
        · refine le_of_le_of_eq ?_ (congrArg
            (fun c => if c = 0 then stdSimplex.asOrderHom a.1.1 l else (0 : Fin 2))
            (asOrderHom_eq_of_mem_bothEnds h k l))
          exact ite_le_ite_of_le 0 ((stdSimplex.asOrderHom a.1.1).monotone hkl)
        · exact le_of_eq ((ite_eq_zero (asOrderHom_eq_zero_of_mem_initialEnd h k)).trans
            (ite_eq_zero (asOrderHom_eq_zero_of_mem_initialEnd h l)).symm) })
  naturality d d' θ := by
    ext a
    rfl

/-- A vertex of the square. -/
abbrev cornerPoint (i j : Fin 2) : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌ :=
  (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j)

/-- A triangle shows that the second edge is invertible when the first and the edges of a second
triangle with the same composite are. -/
theorem isInvertibleEdge_of_triangles {X : SSet.{u}} [Quasicategory X] {a b c b' : X _⦋0⦌}
    {f : Edge a b} {g : Edge b c} {d : Edge a c} {f' : Edge a b'} {g' : Edge b' c}
    (s : Edge.CompStruct f g d) (s' : Edge.CompStruct f' g' d)
    (hf : X.IsInvertibleEdge f.edge) (hf' : X.IsInvertibleEdge f'.edge)
    (hg' : X.IsInvertibleEdge g'.edge) : X.IsInvertibleEdge g.edge := by
  rw [← s'.d₀] at hg'
  rw [← s'.d₂] at hf'
  have hd := (Canon.isEquivalenceEdge_triangle s'.simplex hg').1 hf'
  have he : X.δ 1 s'.simplex = X.δ 1 s.simplex := s'.d₁.trans s.d₁.symm
  rw [← s.d₂] at hf
  exact s.d₀ ▸ (Canon.isEquivalenceEdge_triangle_left s.simplex hf).2
    (cast (congrArg X.IsInvertibleEdge he) hd)

variable {x y : (coneLim p) _⦋0⦌}

/-- An edge of cones that is invertible at the vertices of the stages has a right inverse with
the same property. -/
theorem exists_compStruct_of_isInvertibleAtVertices (e : Edge x y)
    (he : IsInvertibleAtVertices e.edge) :
    ∃ (g : Edge y x) (d : Edge x x), Nonempty (Edge.CompStruct e g d) ∧
      Nonempty (Edge.CompStruct (Edge.id x) (Edge.id x) d) ∧
      IsInvertibleAtVertices g.edge := by
  let E : (Δ[1] : SSet.{u}) ⟶ coneLim p := yonedaEquiv.symm e.edge
  have hid : E.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 _)) = e.edge :=
    (yonedaEquiv_symm_app_objEquiv_symm e.edge _).trans (Functor.map_id_apply (coneLim p) _ _)
  have hsrc : E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x := by
    refine Eq.trans ?_ e.src_eq
    rw [← hid, ← δ_naturality_apply]
    exact congrArg (E.app _) (stdSimplex.objEquiv.injective (by ext i; fin_cases i; rfl))
  have htgt : E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = y := by
    refine Eq.trans ?_ e.tgt_eq
    rw [← hid, ← δ_naturality_apply]
    exact congrArg (E.app _) (stdSimplex.objEquiv.injective (by ext i; fin_cases i; rfl))
  have hdeg : E.app (op ⦋1⦌) ((Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0)) =
      (coneLim p).σ 0 x := by
    rw [σ_naturality_apply, hsrc]
  obtain ⟨F, hF, -⟩ := exists_coneLim_cylinder_extension bothEnds (cornerMap ≫ E)
    fun t ht => by
      obtain ⟨i, rfl⟩ : ∃ i : Fin 2, t = stdSimplex.obj₀Equiv.symm i :=
        ⟨_, (stdSimplex.obj₀Equiv.symm_apply_apply t).symm⟩
      fin_cases i
      · refine cast (congrArg IsInvertibleAtVertices ?_) he
        refine hid.symm.trans (congrArg (E.app _) (stdSimplex.objEquiv.injective ?_))
        ext k
        fin_cases k <;> rfl
      · refine isInvertibleAtVertices_of_isInvertibleEdge
          (cast (congrArg (coneLim p).IsInvertibleEdge ?_) (isEquivalenceEdge_σ x))
        refine hdeg.symm.trans (congrArg (E.app _) (stdSimplex.objEquiv.injective ?_))
        ext k
        fin_cases k <;> rfl
  let sq (a b : ⦋1⦌ ⟶ ⦋1⦌) : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋1⦌ :=
    (stdSimplex.objEquiv.symm a, stdSimplex.objEquiv.symm b)
  let c0 : ⦋1⦌ ⟶ ⦋1⦌ := SimplexCategory.const ⦋1⦌ ⦋1⦌ 0
  let c1 : ⦋1⦌ ⟶ ⦋1⦌ := SimplexCategory.const ⦋1⦌ ⦋1⦌ 1
  let tri (a b : ⦋2⦌ ⟶ ⦋1⦌) : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋2⦌ :=
    (stdSimplex.objEquiv.symm a, stdSimplex.objEquiv.symm b)
  have hface : ∀ (a b : ⦋2⦌ ⟶ ⦋1⦌) (i : Fin 3) (a' b' : ⦋1⦌ ⟶ ⦋1⦌),
      SimplexCategory.δ i ≫ a = a' → SimplexCategory.δ i ≫ b = b' →
        (coneLim p).δ i (F.app _ (tri a b)) = F.app _ (sq a' b') := by
    intro a b i a' b' ha hb
    subst ha hb
    refine (NatTrans.naturality_apply F (SimplexCategory.δ i).op (tri a b)).symm.trans ?_
    exact congrArg (F.app _) (Prod.ext (stdSimplex.objEquiv.injective rfl)
      (stdSimplex.objEquiv.injective rfl))
  have hval : ∀ (a : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋1⦌)
      (ha : a ∈ (Subcomplex.unionProd initialEnd bothEnds).obj _) (r : ⦋1⦌ ⟶ ⦋1⦌),
      cornerMap.app _ ⟨a, ha⟩ = stdSimplex.objEquiv.symm r →
        F.app _ a = E.app _ (stdSimplex.objEquiv.symm r) := fun a ha r hr =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app hF _) ⟨a, ha⟩).trans (congrArg (E.app _) hr)
  have hzero : (stdSimplex.objEquiv.symm c0 : (Δ[1] : SSet.{u}) _⦋1⦌) ∈ initialEnd.obj _ := by
    refine (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.const ⦋1⦌ ⦋0⦌ 0,
      stdSimplex.objEquiv.injective ?_⟩
    ext k
    fin_cases k <;> rfl
  have hone : (stdSimplex.objEquiv.symm c1 : (Δ[1] : SSet.{u}) _⦋1⦌) ∈ bothEnds.obj _ := by
    refine Or.inr ((Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.const ⦋1⦌ ⦋0⦌ 0,
      stdSimplex.objEquiv.injective ?_⟩)
    ext k
    fin_cases k <;> rfl
  have hdeg' : E.app (op ⦋1⦌) (stdSimplex.objEquiv.symm c0) = (coneLim p).σ 0 x := by
    refine Eq.trans (congrArg (E.app _) (stdSimplex.objEquiv.injective ?_)) hdeg
    ext k
    fin_cases k <;> rfl
  have hleft : F.app _ (sq (𝟙 _) c0) = e.edge := by
    refine (hval _ ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (Or.inl hzero))) (𝟙 _)
      (stdSimplex.objEquiv.injective ?_)).trans hid
    ext k
    fin_cases k <;> rfl
  have hbot : F.app _ (sq c0 (𝟙 _)) = (coneLim p).σ 0 x := by
    refine (hval _ ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hzero)) c0
      (stdSimplex.objEquiv.injective ?_)).trans hdeg'
    ext k
    fin_cases k <;> rfl
  have hright : F.app _ (sq (𝟙 _) c1) = (coneLim p).σ 0 x := by
    refine (hval _ ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl hone)) c0
      (stdSimplex.objEquiv.injective ?_)).trans hdeg'
    ext k
    fin_cases k <;> rfl
  let tA := F.app _ (tri (SimplexCategory.σ 0) (SimplexCategory.σ 1))
  let tB := F.app _ (tri (SimplexCategory.σ 1) (SimplexCategory.σ 0))
  have hA₂ : (coneLim p).δ 2 tA = (coneLim p).σ 0 x := by
    refine (hface _ _ 2 c0 (𝟙 _) ?_ ?_).trans hbot <;> ext k <;> fin_cases k <;> rfl
  have hA₀ : (coneLim p).δ 0 tA = (coneLim p).σ 0 x := by
    refine (hface _ _ 0 (𝟙 _) c1 ?_ ?_).trans hright <;> ext k <;> fin_cases k <;> rfl
  have hB₂ : (coneLim p).δ 2 tB = e.edge := by
    refine (hface _ _ 2 (𝟙 _) c0 ?_ ?_).trans hleft <;> ext k <;> fin_cases k <;> rfl
  have hdiag : (coneLim p).δ 1 tA = (coneLim p).δ 1 tB := by
    refine (hface _ _ 1 (𝟙 _) (𝟙 _) ?_ ?_).trans (hface _ _ 1 (𝟙 _) (𝟙 _) ?_ ?_).symm <;>
      ext k <;> fin_cases k <;> rfl
  let d : Edge x x := Edge.mk ((coneLim p).δ 1 tA)
    (((coneLim p).δ_comp_δ_apply (i := 1) (j := 1) le_rfl tA).symm.trans
      ((congrArg ((coneLim p).δ 1) hA₂).trans ((coneLim p).δ_comp_σ_succ_apply (i := 0) x)))
    (((coneLim p).δ_comp_δ_apply (i := 0) (j := 0) le_rfl tA).trans
      ((congrArg ((coneLim p).δ 0) hA₀).trans ((coneLim p).δ_comp_σ_self_apply (i := 0) x)))
  let g : Edge y x := Edge.mk ((coneLim p).δ 0 tB)
    (((coneLim p).δ_comp_δ_apply (i := 0) (j := 1) (Fin.zero_le _) tB).symm.trans
      ((congrArg ((coneLim p).δ 0) hB₂).trans e.tgt_eq))
    (((coneLim p).δ_comp_δ_apply (i := 0) (j := 0) le_rfl tB).symm.trans
      ((congrArg ((coneLim p).δ 0) hdiag.symm).trans d.tgt_eq))
  let sA : Edge.CompStruct (Edge.id x) (Edge.id x) d := Edge.CompStruct.mk tA hA₂ hA₀ rfl
  let sB : Edge.CompStruct e g d := Edge.CompStruct.mk tB hB₂ rfl hdiag.symm
  refine ⟨g, d, ⟨sB⟩, ⟨sA⟩, fun m σ j v => ?_⟩
  exact isInvertibleEdge_of_triangles (sB.map (coneEvalAt p σ j v))
    (sA.map (coneEvalAt p σ j v)) (he m σ j v)
    (isEquivalenceEdge_mk'_app (isEquivalenceEdge_σ x) (coneEvalAt p σ j v))
    (isEquivalenceEdge_mk'_app (isEquivalenceEdge_σ x) (coneEvalAt p σ j v))

variable (p) in
/-- An edge of the simplicial set of cones is invertible exactly when it is invertible at the
vertices of the stages. -/
theorem isInvertibleEdge_coneLim_iff (e : (coneLim p) _⦋1⦌) :
    (coneLim p).IsInvertibleEdge e ↔ IsInvertibleAtVertices e := by
  refine ⟨isInvertibleAtVertices_of_isInvertibleEdge, fun he => ?_⟩
  obtain ⟨g, d, ⟨s⟩, ⟨s'⟩, hg⟩ := exists_compStruct_of_isInvertibleAtVertices (Edge.mk' e) he
  obtain ⟨f, d', ⟨t⟩, ⟨t'⟩, -⟩ := exists_compStruct_of_isInvertibleAtVertices g hg
  refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' e) rfl ?_
  rw [Canon.isEquivalenceEdge_iff_isIso_homMk]
  have hid : ∀ {a : (coneLim p) _⦋0⦌} {d : Edge a a},
      Edge.CompStruct (Edge.id a) (Edge.id a) d →
        HomotopyCategory₂.homMk d.toTruncated = 𝟙 _ := fun {a d} c => by
    rw [← c.toTruncated.homotopyCategory₂_fac, Edge.toTruncated_id, HomotopyCategory₂.homMk_id,
      Category.comp_id]
  have h₁ := s.toTruncated.homotopyCategory₂_fac.trans (hid s')
  have h₂ := t.toTruncated.homotopyCategory₂_fac.trans (hid t')
  refine ⟨HomotopyCategory₂.homMk g.toTruncated, h₁, ?_⟩
  have he' : HomotopyCategory₂.homMk (Edge.mk' e).toTruncated =
      HomotopyCategory₂.homMk f.toTruncated := by
    rw [← Category.comp_id (HomotopyCategory₂.homMk (Edge.mk' e).toTruncated), ← h₂,
      ← Category.assoc, h₁, Category.id_comp]
  rw [he', h₂]

variable (p) in
/-- The restriction of cones to a simplicial subset of the shape is an isofibration. -/
theorem isIsofibration_coneRestrict {L : SSet.{u}} (q : L ⟶ K) (S : L.Subcomplex) :
    IsIsofibration (coneRestrict p S.ι q) := by
  refine ⟨inferInstance, inferInstance, inferInstance, fun x y f ⟨I⟩ => ?_⟩
  let G : (Δ[1] : SSet.{u}) ⊗ Δ[0] ⟶ coneLim (pullDiagram p (S.ι ≫ q)) :=
    fst _ _ ≫ yonedaEquiv.symm f.edge
  have hvert : ∀ t : (Δ[0] : SSet.{u}) _⦋0⦌, G.app _ (verticalEdge t) = f.edge := fun t =>
    (yonedaEquiv_symm_app_objEquiv_symm f.edge _).trans (Functor.map_id_apply _ _ _)
  have hinv : (coneLim (pullDiagram p (S.ι ≫ q))).IsInvertibleEdge f.edge := ⟨I.ofEq rfl⟩
  let U := Subcomplex.unionProd initialEnd.{u} (⊥ : (Δ[0] : SSet.{u}).Subcomplex)
  have w : U.ι ≫ G = (SSet.const x : (U : SSet.{u}) ⟶ _) ≫ coneRestrict p S.ι q := by
    ext d ⟨⟨r, t⟩, hu⟩
    obtain ⟨θ, rfl⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1
      (((Subcomplex.mem_unionProd_iff _ _ _).1 hu).resolve_left id)
    refine (NatTrans.naturality_apply (yonedaEquiv.symm f.edge) θ.op _).trans ?_
    refine Eq.trans ?_ (NatTrans.naturality_apply (coneRestrict p S.ι q) _ x).symm
    refine (congrArg ((coneLim _).map θ.op) (Eq.trans ?_ f.src_eq)).trans
      (congrArg (fun φ => (coneLim (pullDiagram p (S.ι ≫ q))).map φ ((coneRestrict p S.ι q).app _ x))
        (Quiver.Hom.unop_inj (Subsingleton.elim _ _)))
    rw [← hvert (stdSimplex.obj₀Equiv.symm 0), ← δ_naturality_apply]
    exact congrArg (fun w => (yonedaEquiv.symm f.edge).app _ w)
      (stdSimplex.objEquiv.injective (by ext k; fin_cases k; rfl))
  obtain ⟨F, hF, hFG, hFinv⟩ := exists_coneLim_cylinder_lift q S
    (⊥ : (Δ[0] : SSet.{u}).Subcomplex) (SSet.const x : (U : SSet.{u}) ⟶ _) G w
    (fun _ ht => ht.elim) fun t => (hvert t).symm ▸
      isInvertibleAtVertices_of_isInvertibleEdge hinv
  let t₀ : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let e := F.app (op ⦋1⦌) (verticalEdge t₀)
  have hsrc : (coneLim (pullDiagram p q)).δ 1 e = x := by
    rw [← δ_naturality_apply]
    have hmem : ((Δ[1] : SSet.{u}) ⊗ Δ[0]).δ 1 (verticalEdge t₀) ∈ U.obj (op ⦋0⦌) :=
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr
        ((Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨𝟙 _,
          stdSimplex.objEquiv.injective (by ext k; fin_cases k; rfl)⟩))
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hF (op ⦋0⦌)) ⟨_, hmem⟩).trans
      (CatLimits.map_const_zero x)
  obtain ⟨J⟩ := (isInvertibleEdge_coneLim_iff _ e).2 (hFinv t₀)
  refine ⟨_, Edge.mk e hsrc rfl, ⟨J.ofEq rfl⟩, ?_⟩
  exact (congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[0] ⟶ coneLim (pullDiagram p (S.ι ≫ q)) =>
    φ.app (op ⦋1⦌) (verticalEdge t₀)) hFG).trans
    (hvert t₀)

end InfinityCat
