import Canon.AlgebraicTopology.Spectrum.Equivariant.Diagram.GSpace
import Canon.AlgebraicTopology.Spectrum.ChangeOfUniverse.Equivariant
import Canon.AlgebraicTopology.Spectrum.Equivariant.Diagram.GInnerProductSpace
import Canon.AlgebraicTopology.Spectrum.Equivariant.Diagram.IsoCat
import Canon.AlgebraicTopology.Spectrum.Orthogonal.CoordinateFree
import Mathlib.Analysis.InnerProductSpace.TensorProduct


universe w u v

open CategoryTheory TensorProduct

noncomputable section

namespace GInnerProductSpace

variable {G : Type w} [Group G] [TopologicalSpace G]

def evalAction (Y : EuclideanSpaceCat.{v} ⥤ TopCat.{v})
    (hY : ∀ V W, Continuous fun p : (V ⟶ W) × Y.obj V => Y.map p.1 p.2)
    (V : GInnerProductSpace.{w, v} G) : ContAction TopCat.{v} G :=
  have hρ : @Continuous G (V.toEuclideanSpaceCat ⟶ V.toEuclideanSpaceCat) _ _
      fun g => (V.act g).toLinearIsometry :=
    continuous_induced_rng.2 (continuous_clm_apply.2 fun x => V.continuous_act x)
  ⟨⟨Y.obj V.toEuclideanSpaceCat,
    { toFun g := Y.map (V.act g).toLinearIsometry
      map_one' := by rw [map_one]; exact Y.map_id _
      map_mul' g h := by rw [map_mul, End.mul_def, ← Y.map_comp]; rfl }⟩,
    (Action.isContinuous_def _).2 (((hY _ _).comp (hρ.prodMap continuous_id)).congr
      fun _ => rfl)⟩

end GInnerProductSpace

open GInnerProductSpace

namespace CoordinateFree.GUniverse

variable {G : Type w} [Group G] [TopologicalSpace G] {U : Type u} [NormedAddCommGroup U]
  [InnerProductSpace ℝ U] (𝒰 : GUniverse G U)

def reps : Set (GInnerProductSpace.{w, v} G) :=
  {V | ∃ W ∈ 𝒰.indexingSet.carrier, ∃ e : V ≃ₗᵢ[ℝ] W, ∀ g x, (e (V.act g x) : U) = 𝒰.act g (e x)}

structure CofinalSubcollection where
  carrier : Set (GInnerProductSpace.{w, v} G)
  subset_reps : carrier ⊆ 𝒰.reps
  exists_zero : ∃ Z ∈ carrier, Module.finrank ℝ Z = 0
  exists_sum : ∀ V ∈ carrier, ∀ W ∈ carrier, ∃ X ∈ carrier, ∃ (i : V →ₗᵢ[ℝ] X) (j : W →ₗᵢ[ℝ] X),
    IsEquivariant V X i ∧ IsEquivariant W X j ∧ (∀ x y, inner ℝ (i x) (j y) = 0) ∧
      LinearMap.range i.toLinearMap ⊔ LinearMap.range j.toLinearMap = ⊤
  cofinal : ∀ V ∈ 𝒰.reps, ∃ W ∈ carrier, ∃ f : V →ₗᵢ[ℝ] W, IsEquivariant V W f

def IsTensorClosed : Prop :=
  ∀ V ∈ 𝒰.reps.{w, u, v}, ∀ W ∈ 𝒰.reps.{w, u, v}, ∃ X ∈ 𝒰.reps.{w, u, v},
    ∃ e : (V ⊗[ℝ] W) ≃ₗᵢ[ℝ] X, ∀ g v w, e (V.act g v ⊗ₜ W.act g w) = X.act g (e (v ⊗ₜ w))

def subRep (S : Submodule ℝ U) (hS : S ∈ 𝒰.indexingSet.carrier) : GInnerProductSpace.{w, u} G :=
  haveI := hS.1
  { carrier := S
    act :=
      { toFun g :=
          { toFun v := ⟨𝒰.act g v, hS.2 g v v.2⟩
            invFun v := ⟨𝒰.act g⁻¹ v, hS.2 g⁻¹ v v.2⟩
            map_add' _ _ := Subtype.ext (map_add _ _ _)
            map_smul' _ _ := Subtype.ext (map_smul _ _ _)
            left_inv v := Subtype.ext (show (𝒰.act g⁻¹ * 𝒰.act g) v = v by
              rw [← map_mul, inv_mul_cancel, map_one]; rfl)
            right_inv v := Subtype.ext (show (𝒰.act g * 𝒰.act g⁻¹) v = v by
              rw [← map_mul, mul_inv_cancel, map_one]; rfl)
            norm_map' v := (𝒰.act g).norm_map v }
        map_one' := LinearIsometryEquiv.ext fun v => Subtype.ext (show 𝒰.act 1 v = v by
          rw [map_one]; rfl)
        map_mul' g h := LinearIsometryEquiv.ext fun v => Subtype.ext
          (show 𝒰.act (g * h) v = 𝒰.act g (𝒰.act h v) by rw [map_mul]; rfl) }
    continuous_act v := (𝒰.continuous_act v).subtype_mk _ }

/-- The collection `V(U)` of all representations isomorphic to indexing spaces of the universe `U`
is itself a **cofinal subcollection**: it has a zero member, is closed under orthogonal sums (`U`
contains a copy of each indexing space orthogonal to any other) and contains a space around each of
its members. It is the case `W = V(U)` of Variant 2.2, so what is said of the category `I_G^W` for a
cofinal subcollection `W` holds of `I_G^V`.

See more: mandell-may-equivariant-orthogonal p.36
Convention: this is only the object collection of `I_G^V`, with the closure that its direct sum needs (the case `W = V(U)` of Variant 2.2); the arrows, their conjugation action and composition are those of `GIsoCat`, and the monoidal structure is `GIsoCat.symmetricCategory`. -/
def repsCofinal : 𝒰.CofinalSubcollection.{w, u, u} where
  carrier := 𝒰.reps
  subset_reps := subset_rfl
  exists_zero :=
    have hbot : (⊥ : Submodule ℝ U) ∈ 𝒰.indexingSet.carrier :=
      ⟨inferInstance, fun g x hx => by rw [(Submodule.mem_bot ℝ).1 hx, map_zero]; exact zero_mem _⟩
    ⟨𝒰.subRep ⊥ hbot, ⟨⊥, hbot, LinearIsometryEquiv.refl ℝ _, fun _ _ => rfl⟩,
      finrank_bot (R := ℝ) (M := U)⟩
  exists_sum V hV W hW := by
    obtain ⟨A, hA, e₁, he₁⟩ := hV
    obtain ⟨B, hB, e₂, he₂⟩ := hW
    have := hA.1
    have := hB.1
    obtain ⟨f, hf, hfo⟩ := 𝒰.exists_copy B A hB.1 hA.1 hB.2
    have hS : A ⊔ LinearMap.range f.toLinearMap ∈ 𝒰.indexingSet.carrier := by
      refine ⟨inferInstance, fun g u hu => ?_⟩
      obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 hu
      obtain ⟨b, rfl⟩ := LinearMap.mem_range.1 hc
      rw [map_add]
      refine Submodule.add_mem_sup (hA.2 g a ha) ?_
      exact ⟨⟨𝒰.act g b, hB.2 g b b.2⟩, hf g b _ rfl⟩
    let i : V →ₗᵢ[ℝ] 𝒰.subRep _ hS :=
      { toFun v := ⟨e₁ v, Submodule.mem_sup_left (e₁ v).2⟩
        map_add' x y := Subtype.ext (show ((e₁ (x + y) : A) : U) = e₁ x + e₁ y by
          rw [map_add]; rfl)
        map_smul' c x := Subtype.ext (show ((e₁ (c • x) : A) : U) = c • (e₁ x : U) by
          rw [map_smul]; rfl)
        norm_map' v := e₁.norm_map v }
    let j : W →ₗᵢ[ℝ] 𝒰.subRep _ hS :=
      { toFun w := ⟨f (e₂ w), Submodule.mem_sup_right (LinearMap.mem_range_self _ _)⟩
        map_add' x y := Subtype.ext (show f (e₂ (x + y)) = f (e₂ x) + f (e₂ y) by
          rw [map_add, map_add])
        map_smul' c x := Subtype.ext (show f (e₂ (c • x)) = c • f (e₂ x) by
          rw [map_smul, map_smul])
        norm_map' w := (f.norm_map _).trans (e₂.norm_map w) }
    refine ⟨𝒰.subRep _ hS, ⟨_, hS, LinearIsometryEquiv.refl ℝ _, fun _ _ => rfl⟩, i, j,
      fun g x => Subtype.ext (he₁ g x),
      fun g y => Subtype.ext (hf g (e₂ y) (e₂ (W.act g y)) (he₂ g y)),
      fun x y => show inner ℝ ((e₁ x : A) : U) (f (e₂ y)) = 0 from
        Submodule.inner_right_of_mem_orthogonal (e₁ x).2 (hfo _), ?_⟩
    refine eq_top_iff.2 fun ⟨u, hu⟩ _ => ?_
    obtain ⟨a, ha, c, hc, hac⟩ := Submodule.mem_sup.1 hu
    obtain ⟨b, rfl⟩ := LinearMap.mem_range.1 hc
    have : (⟨u, hu⟩ : 𝒰.subRep _ hS) = i (e₁.symm ⟨a, ha⟩) + j (e₂.symm b) :=
      Subtype.ext (show u = ((e₁ (e₁.symm ⟨a, ha⟩) : A) : U) + f (e₂ (e₂.symm b)) by
        rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply, ← hac]
        rfl)
    rw [this]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _)
  cofinal V hV := ⟨V, hV, LinearIsometry.id, fun _ _ => rfl⟩

end CoordinateFree.GUniverse

variable {G : Type w} [Group G] [TopologicalSpace G]

namespace GIsoCat

variable {𝒱 : Set (GInnerProductSpace.{w, v} G)}

private theorem hom_ext {A B : GIsoCat 𝒱} {f g : A ⟶ B}
    (h : ∀ x, (@id (A.obj ≃ₗᵢ[ℝ] B.obj) f) x = (@id (A.obj ≃ₗᵢ[ℝ] B.obj) g) x) : f = g :=
  LinearIsometryEquiv.ext h

private theorem trans_apply {A B C : GIsoCat 𝒱} (f : A ⟶ B) (g : B ⟶ C) (x : A.obj) :
    (LinearIsometryEquiv.trans f g : A.obj ≃ₗᵢ[ℝ] C.obj) x =
      DFunLike.coe (F := B.obj ≃ₗᵢ[ℝ] C.obj) g (DFunLike.coe (F := A.obj ≃ₗᵢ[ℝ] B.obj) f x) :=
  rfl

private theorem equiv_trans_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B C : GIsoCat 𝒱} (e : E ≃ₗᵢ[ℝ] B.obj) (g : B ⟶ C) (x : E) :
    (LinearIsometryEquiv.trans e g : E ≃ₗᵢ[ℝ] C.obj) x =
      DFunLike.coe (F := B.obj ≃ₗᵢ[ℝ] C.obj) g (e x) :=
  rfl

private theorem trans_equiv_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A B : GIsoCat 𝒱} (f : A ⟶ B) (e : B.obj ≃ₗᵢ[ℝ] E) (x : A.obj) :
    (LinearIsometryEquiv.trans f e : A.obj ≃ₗᵢ[ℝ] E) x =
      e (DFunLike.coe (F := A.obj ≃ₗᵢ[ℝ] B.obj) f x) :=
  rfl

private theorem apply_zero {A B : GIsoCat 𝒱} (f : A ⟶ B) :
    DFunLike.coe (F := A.obj ≃ₗᵢ[ℝ] B.obj) f 0 = 0 :=
  map_zero (F := A.obj ≃ₗᵢ[ℝ] B.obj) f

private theorem toLinearIsometry_apply {A B : GIsoCat 𝒱} (f : A ⟶ B) (x : A.obj) :
    LinearIsometryEquiv.toLinearIsometry (f : A.obj ≃ₗᵢ[ℝ] B.obj) x =
      DFunLike.coe (F := A.obj ≃ₗᵢ[ℝ] B.obj) f x :=
  rfl

end GIsoCat

theorem OnePoint.continuous_map_uncurry_of_norm_eq {P E F : Type*} [TopologicalSpace P]
    [NormedAddCommGroup E] [ProperSpace E] [NormedAddCommGroup F] (φ : P → E → F)
    (hφ : Continuous fun q : P × E => φ q.1 q.2) (hn : ∀ p x, ‖φ p x‖ = ‖x‖) :
    Continuous fun q : P × OnePoint E => OnePoint.map (φ q.1) q.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨p, x⟩ => ?_
  induction x using OnePoint.rec with
  | infty =>
    refine (nhds_basis_opens _).tendsto_right_iff.2 fun s ⟨hs, hso⟩ => ?_
    obtain ⟨-, hK⟩ := (OnePoint.isOpen_iff_of_mem hs).1 hso
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    have ho : IsOpen ((↑) '' Metric.closedBall (0 : E) R : Set (OnePoint E))ᶜ :=
      ((isCompact_closedBall (0 : E) R).image OnePoint.continuous_coe).isClosed.isOpen_compl
    refine Filter.mem_of_superset (prod_mem_nhds Filter.univ_mem
      (ho.mem_nhds fun ⟨y, _, hy⟩ => OnePoint.coe_ne_infty y hy)) ?_
    rintro ⟨q, y⟩ ⟨-, hy⟩
    induction y using OnePoint.rec with
    | infty => exact hs
    | coe y =>
      by_contra hmem
      have h := hR hmem
      rw [mem_closedBall_zero_iff, hn] at h
      exact hy ⟨y, mem_closedBall_zero_iff.2 h, rfl⟩
  | coe x =>
    have he : Topology.IsOpenEmbedding
        (Prod.map id ((↑) : E → OnePoint E) : P × E → P × OnePoint E) :=
      Topology.IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
    exact (he.continuousAt_iff (x := (p, x))).1 (OnePoint.continuous_coe.comp hφ).continuousAt

section OrthSum

variable {X V W Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

structure LinearIsometry.IsOrthSum (i : V →ₗᵢ[ℝ] X) (j : W →ₗᵢ[ℝ] X) : Prop where
  inner_eq_zero : ∀ v w, inner ℝ (i v) (j w) = 0
  range_sup : LinearMap.range i.toLinearMap ⊔ LinearMap.range j.toLinearMap = ⊤

variable [CompleteSpace X] [CompleteSpace V] [CompleteSpace W] in
def LinearIsometry.sumLift (i : V →ₗᵢ[ℝ] X) (j : W →ₗᵢ[ℝ] X) (a : V →ₗᵢ[ℝ] Y)
    (b : W →ₗᵢ[ℝ] Y) : X →L[ℝ] Y :=
  a.toContinuousLinearMap.comp i.toContinuousLinearMap.adjoint +
    b.toContinuousLinearMap.comp j.toContinuousLinearMap.adjoint

namespace LinearIsometry

theorem adjoint_apply_self [CompleteSpace X] [CompleteSpace V] (i : V →ₗᵢ[ℝ] X) (v : V) :
    i.toContinuousLinearMap.adjoint (i v) = v :=
  ContinuousLinearMap.ext_iff.1 i.adjoint_comp_self v

namespace IsOrthSum

variable {i : V →ₗᵢ[ℝ] X} {j : W →ₗᵢ[ℝ] X} (h : i.IsOrthSum j)
include h

theorem symm : j.IsOrthSum i :=
  ⟨fun w v => by rw [real_inner_comm]; exact h.inner_eq_zero v w, by rw [sup_comm]; exact h.2⟩

theorem exists_eq_add (x : X) : ∃ v w, x = i v + j w := by
  have hx : x ∈ LinearMap.range i.toLinearMap ⊔ LinearMap.range j.toLinearMap :=
    h.range_sup ▸ Submodule.mem_top
  obtain ⟨_, ⟨v, rfl⟩, _, ⟨w, rfl⟩, hx⟩ := Submodule.mem_sup.1 hx
  exact ⟨v, w, hx.symm⟩

theorem induction {P : X → Prop} (inl : ∀ v, P (i v)) (inr : ∀ w, P (j w))
    (add : ∀ x y, P x → P y → P (x + y)) (x : X) : P x := by
  obtain ⟨v, w, rfl⟩ := h.exists_eq_add x
  exact add _ _ (inl v) (inr w)

omit h in
theorem of_forall_mem {i : V →ₗᵢ[ℝ] X} {j : W →ₗᵢ[ℝ] X} (h' : ∀ v w, inner ℝ (i v) (j w) = 0)
    (hm : ∀ x, x ∈ LinearMap.range i.toLinearMap ⊔ LinearMap.range j.toLinearMap) :
    i.IsOrthSum j :=
  ⟨h', eq_top_iff.2 fun x _ => hm x⟩

theorem comp_equiv {V' W' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (f : V' ≃ₗᵢ[ℝ] V) (g : W' ≃ₗᵢ[ℝ] W) :
    (i.comp f.toLinearIsometry).IsOrthSum (j.comp g.toLinearIsometry) :=
  of_forall_mem (fun _ _ => h.inner_eq_zero _ _) fun x => by
    obtain ⟨v, w, rfl⟩ := h.exists_eq_add x
    refine Submodule.add_mem_sup ⟨f.symm v, ?_⟩ ⟨g.symm w, ?_⟩ <;>
      simp only [LinearIsometry.coe_toLinearMap, LinearIsometry.coe_comp, Function.comp_apply,
        LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply]

omit h in
theorem of_subsingleton [Subsingleton V] (i : V →ₗᵢ[ℝ] X) :
    i.IsOrthSum (LinearIsometry.id : X →ₗᵢ[ℝ] X) :=
  of_forall_mem (fun v _ => by rw [Subsingleton.elim v 0, map_zero, inner_zero_left])
    fun x => Submodule.mem_sup_right ⟨x, rfl⟩

variable [CompleteSpace X] [CompleteSpace V] [CompleteSpace W]

omit [CompleteSpace V] in
theorem adjoint_inr_apply_inl (v : V) : j.toContinuousLinearMap.adjoint (i v) = 0 :=
  ext_inner_right ℝ fun y => by
    rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left]; exact h.inner_eq_zero v y

theorem sumLift_inl (a : V →ₗᵢ[ℝ] Y) (b : W →ₗᵢ[ℝ] Y) (v : V) : sumLift i j a b (i v) = a v := by
  simp only [sumLift, add_apply, ContinuousLinearMap.comp_apply,
    adjoint_apply_self, h.adjoint_inr_apply_inl, map_zero, add_zero, coe_toContinuousLinearMap]

theorem sumLift_inr (a : V →ₗᵢ[ℝ] Y) (b : W →ₗᵢ[ℝ] Y) (w : W) : sumLift i j a b (j w) = b w := by
  simp only [sumLift, add_apply, ContinuousLinearMap.comp_apply,
    adjoint_apply_self, h.symm.adjoint_inr_apply_inl, map_zero, zero_add,
    coe_toContinuousLinearMap]

theorem norm_sumLift (a : V →ₗᵢ[ℝ] Y) (b : W →ₗᵢ[ℝ] Y) (hab : ∀ v w, inner ℝ (a v) (b w) = 0)
    (x : X) : ‖sumLift i j a b x‖ = ‖x‖ := by
  obtain ⟨v, w, rfl⟩ := h.exists_eq_add x
  rw [map_add, h.sumLift_inl, h.sumLift_inr, norm_add_eq_sqrt_iff_real_inner_eq_zero.2 (hab v w),
    norm_add_eq_sqrt_iff_real_inner_eq_zero.2 (h.inner_eq_zero v w), a.norm_map, b.norm_map,
    i.norm_map, j.norm_map]

def isometry (a : V →ₗᵢ[ℝ] Y) (b : W →ₗᵢ[ℝ] Y) (hab : ∀ v w, inner ℝ (a v) (b w) = 0) :
    X →ₗᵢ[ℝ] Y :=
  ⟨(sumLift i j a b).toLinearMap, h.norm_sumLift a b hab⟩

@[simp] theorem isometry_inl (a : V →ₗᵢ[ℝ] Y) (b : W →ₗᵢ[ℝ] Y) hab (v : V) :
    h.isometry a b hab (i v) = a v := h.sumLift_inl a b v

@[simp] theorem isometry_inr (a : V →ₗᵢ[ℝ] Y) (b : W →ₗᵢ[ℝ] Y) hab (w : W) :
    h.isometry a b hab (j w) = b w := h.sumLift_inr a b w

def equiv {a : V →ₗᵢ[ℝ] Y} {b : W →ₗᵢ[ℝ] Y} (h' : a.IsOrthSum b) : X ≃ₗᵢ[ℝ] Y :=
  LinearIsometryEquiv.ofSurjective (h.isometry a b h'.inner_eq_zero) fun y => by
    induction y using h'.induction with
    | inl v => exact ⟨i v, h.isometry_inl ..⟩
    | inr w => exact ⟨j w, h.isometry_inr ..⟩
    | add y y' hy hy' =>
      obtain ⟨x, rfl⟩ := hy
      obtain ⟨x', rfl⟩ := hy'
      exact ⟨x + x', map_add _ _ _⟩

@[simp] theorem equiv_inl {a : V →ₗᵢ[ℝ] Y} {b : W →ₗᵢ[ℝ] Y} (h' : a.IsOrthSum b) (v : V) :
    h.equiv h' (i v) = a v := h.sumLift_inl a b v

@[simp] theorem equiv_inr {a : V →ₗᵢ[ℝ] Y} {b : W →ₗᵢ[ℝ] Y} (h' : a.IsOrthSum b) (w : W) :
    h.equiv h' (j w) = b w := h.sumLift_inr a b w

end IsOrthSum

section Assoc

variable {A B C P Q R : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [CompleteSpace A]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
  [NormedAddCommGroup C] [InnerProductSpace ℝ C] [CompleteSpace C]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
  [NormedAddCommGroup R] [InnerProductSpace ℝ R]
  {i₁ : A →ₗᵢ[ℝ] P} {j₁ : B →ₗᵢ[ℝ] P} {i₂ : B →ₗᵢ[ℝ] Q} {j₂ : C →ₗᵢ[ℝ] Q}

omit [CompleteSpace C] [CompleteSpace Q] in
theorem IsOrthSum.assoc (h₁ : i₁.IsOrthSum j₁) (h₂ : i₂.IsOrthSum j₂) {i₃ : A →ₗᵢ[ℝ] R}
    {j₃ : Q →ₗᵢ[ℝ] R} (h₃ : i₃.IsOrthSum j₃) :
    (h₁.isometry i₃ (j₃.comp i₂) fun a b => _root_.id (h₃.inner_eq_zero a (i₂ b))).IsOrthSum
      (j₃.comp j₂) := by
  refine IsOrthSum.of_forall_mem (fun p c => ?_) fun x => ?_
  · induction p using h₁.induction with
    | inl a => rw [h₁.isometry_inl]; exact h₃.inner_eq_zero a (j₂ c)
    | inr b =>
      rw [h₁.isometry_inr]
      exact (j₃.inner_map_map (i₂ b) (j₂ c)).trans (h₂.inner_eq_zero b c)
    | add p q hp hq => rw [map_add, inner_add_left, hp, hq, add_zero]
  · induction x using h₃.induction with
    | inl a => exact Submodule.mem_sup_left ⟨i₁ a, h₁.isometry_inl ..⟩
    | inr t =>
      induction t using h₂.induction with
      | inl b => exact Submodule.mem_sup_left ⟨j₁ b, h₁.isometry_inr ..⟩
      | inr c => exact Submodule.mem_sup_right ⟨c, rfl⟩
      | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | add p q hp hq => exact add_mem hp hq

omit [CompleteSpace A] [CompleteSpace P] in
theorem IsOrthSum.assoc' (h₁ : i₁.IsOrthSum j₁) (h₂ : i₂.IsOrthSum j₂) {i₄ : P →ₗᵢ[ℝ] R}
    {j₄ : C →ₗᵢ[ℝ] R} (h₄ : i₄.IsOrthSum j₄) :
    (i₄.comp i₁).IsOrthSum
      (h₂.isometry (i₄.comp j₁) j₄ fun b c => _root_.id (h₄.inner_eq_zero (j₁ b) c)) := by
  refine IsOrthSum.of_forall_mem (fun a q => ?_) fun x => ?_
  · induction q using h₂.induction with
    | inl b =>
      rw [h₂.isometry_inl]
      exact (i₄.inner_map_map (i₁ a) (j₁ b)).trans (h₁.inner_eq_zero a b)
    | inr c => rw [h₂.isometry_inr]; exact h₄.inner_eq_zero (i₁ a) c
    | add p q hp hq => rw [map_add, inner_add_right, hp, hq, add_zero]
  · induction x using h₄.induction with
    | inl t =>
      induction t using h₁.induction with
      | inl a => exact Submodule.mem_sup_left ⟨a, rfl⟩
      | inr b => exact Submodule.mem_sup_right ⟨i₂ b, h₂.isometry_inl ..⟩
      | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | inr c => exact Submodule.mem_sup_right ⟨j₂ c, h₂.isometry_inr ..⟩
    | add p q hp hq => exact add_mem hp hq

end Assoc

end LinearIsometry

end OrthSum


def GInnerProductSpace.sphere {G : Type v} [Group G] [TopologicalSpace G]
    (V : GInnerProductSpace.{v, v} G) : ContAction.Based G :=
  have hρ : Continuous fun g : G => (V.act g).toLinearIsometry.toContinuousLinearMap :=
    continuous_clm_apply.2 fun x => V.continuous_act x
  have hc : Continuous fun q : G × OnePoint V => OnePoint.map (V.act q.1) q.2 :=
    OnePoint.continuous_map_uncurry_of_norm_eq (fun g x => V.act g x)
      (isBoundedBilinearMap_apply.continuous.comp (hρ.prodMap continuous_id))
      fun g x => (V.act g).norm_map x
  Under.mk (Y := ⟨⟨TopCat.of (OnePoint V),
      { toFun g := TopCat.ofHom ⟨OnePoint.map (V.act g),
          hc.comp (continuous_const.prodMk continuous_id)⟩
        map_one' := TopCat.ext fun x => by
          induction x using OnePoint.rec with
          | infty => rfl
          | coe x => exact congrArg OnePoint.some (by rw [map_one]; rfl)
        map_mul' g h := TopCat.ext fun x => by
          induction x using OnePoint.rec with
          | infty => rfl
          | coe x => exact congrArg OnePoint.some (by rw [map_mul]; rfl) }⟩,
      (Action.isContinuous_def _).2 hc⟩)
    (ObjectProperty.homMk ⟨TopCat.ofHom (ContinuousMap.const _ OnePoint.infty), fun _ => rfl⟩)

def GInnerProductSpace.sphereMap {G : Type v} [Group G] [TopologicalSpace G]
    {V W : GInnerProductSpace.{v, v} G} (f : V ≃ₗᵢ[ℝ] W) : C(OnePoint V, OnePoint W) :=
  ⟨OnePoint.map f, (OnePoint.continuous_map_uncurry_of_norm_eq (fun (_ : Unit) => f)
    (f.continuous.comp continuous_snd) fun _ => f.norm_map).comp
      (Continuous.prodMk (f := fun _ => ()) continuous_const continuous_id)⟩

def GIsoCat.sphereFunctor {G : Type v} [Group G] [TopologicalSpace G]
    (𝒱 : Set (GInnerProductSpace.{v, v} G)) :
    ContinuousGFunctor G (GIsoCat 𝒱) (ContAction.Based.Arrows G) where
  obj V := ⟨V.obj.sphere⟩
  map {V W} f := ⟨GInnerProductSpace.sphereMap (show V.obj ≃ₗᵢ[ℝ] W.obj from f), rfl⟩
  map_id _ := ContAction.Based.Arrows.hom_ext fun x => by
    induction x using OnePoint.rec <;> rfl
  map_comp _ _ := ContAction.Based.Arrows.hom_ext fun x => by
    induction x using OnePoint.rec <;> rfl
  continuous_map V W := by
    have h : Continuous fun f : V ⟶ W =>
        (show V.obj ≃ₗᵢ[ℝ] W.obj from f).toLinearIsometry.toContinuousLinearMap :=
      continuous_induced_dom
    have hu : Continuous fun q : (V ⟶ W) × OnePoint V.obj.carrier =>
        OnePoint.map (show V.obj ≃ₗᵢ[ℝ] W.obj from q.1) q.2 :=
      OnePoint.continuous_map_uncurry_of_norm_eq
        (fun (f : V ⟶ W) x => (show V.obj ≃ₗᵢ[ℝ] W.obj from f) x)
        (isBoundedBilinearMap_apply.continuous.comp (h.prodMap continuous_id))
        fun f => (show V.obj ≃ₗᵢ[ℝ] W.obj from f).norm_map
    exact continuous_induced_rng.2 (ContinuousMap.continuous_of_continuous_uncurry
      (fun f : V ⟶ W => GInnerProductSpace.sphereMap (show V.obj ≃ₗᵢ[ℝ] W.obj from f)) hu)
  map_smul _ _ := ContAction.Based.Arrows.hom_ext fun x => by
    induction x using OnePoint.rec <;> rfl

/-- An **object of the category `J_G^W` of Thom `G`-spaces**: the objects are those of `I_G^W`, the
members of `W`. The space of arrows from `V` to `V'` is the orthogonal embedding space, the Thom
space of the bundle of orthogonal complements over the linear isometries, with composition, its
topology and the action of `G` given as instances, and the sum by
`GThomCat.symmetricCategory`. -/
structure GThomCat (𝒱 : Set (GInnerProductSpace.{w, v} G)) where
  obj : GInnerProductSpace.{w, v} G
  mem : obj ∈ 𝒱

namespace GThomCat

variable {𝒱 : Set (GInnerProductSpace.{w, v} G)}

instance : Category (GThomCat 𝒱) where
  Hom V V' := OrthogonalEmbeddingSpace V.obj.carrier V'.obj.carrier
  id V := OrthogonalEmbeddingSpace.id V.obj.carrier
  comp := OrthogonalEmbeddingSpace.comp
  id_comp f := by
    induction f using OnePoint.rec
    · rfl
    · refine congrArg OnePoint.some (Subtype.ext (Prod.ext ?_ ?_))
      exacts [ContinuousLinearMap.comp_id _, (congrArg (· + _) (map_zero _)).trans (zero_add _)]
  comp_id f := by
    induction f using OnePoint.rec
    · rfl
    · refine congrArg OnePoint.some (Subtype.ext (Prod.ext ?_ ?_))
      exacts [ContinuousLinearMap.id_comp _, add_zero _]
  assoc f g h := by
    induction f using OnePoint.rec <;> induction g using OnePoint.rec <;>
      induction h using OnePoint.rec
    case coe.coe.coe p q r =>
      refine congrArg OnePoint.some (Subtype.ext (Prod.ext rfl ?_))
      exact (congrArg (· + _) (map_add _ _ _)).trans (add_assoc _ _ _)
    all_goals rfl

instance (V V' : GThomCat 𝒱) : TopologicalSpace (V ⟶ V') :=
  inferInstanceAs (TopologicalSpace (OrthogonalEmbeddingSpace V.obj.carrier V'.obj.carrier))

variable {V V' : GInnerProductSpace.{w, v} G}

def conj (g : G) (p : OrthogonalComplementBundle V.carrier V'.carrier) :
    OrthogonalComplementBundle V.carrier V'.carrier :=
  ⟨((V'.act g).toLinearIsometry.toContinuousLinearMap.comp
      (p.1.1.comp (V.act g⁻¹).toLinearIsometry.toContinuousLinearMap), V'.act g p.1.2),
    fun x => show ‖V'.act g (p.1.1 (V.act g⁻¹ x))‖ = ‖x‖ by
      rw [LinearIsometryEquiv.norm_map, p.2.1, LinearIsometryEquiv.norm_map],
    fun x => show inner ℝ (V'.act g (p.1.1 (V.act g⁻¹ x))) (V'.act g p.1.2) = 0 by
      rw [LinearIsometryEquiv.inner_map_map, p.2.2]⟩

instance (V V' : GThomCat 𝒱) : MulAction G (V ⟶ V') where
  smul g := OnePoint.map (conj g)
  one_smul p := by
    induction p using OnePoint.rec with
    | infty => rfl
    | coe p =>
      change OnePoint.some (conj 1 p) = OnePoint.some p
      refine congrArg OnePoint.some
        (Subtype.ext (Prod.ext (ContinuousLinearMap.ext fun x => ?_) ?_))
      · change V'.obj.act 1 (p.1.1 (V.obj.act 1⁻¹ x)) = p.1.1 x
        simp only [inv_one, map_one, LinearIsometryEquiv.coe_one, id_eq]
      · change V'.obj.act 1 p.1.2 = p.1.2
        simp only [map_one, LinearIsometryEquiv.coe_one, id_eq]
  mul_smul g h p := by
    induction p using OnePoint.rec with
    | infty => rfl
    | coe p =>
      change OnePoint.some (conj (g * h) p) = OnePoint.some (conj g (conj h p))
      refine congrArg OnePoint.some
        (Subtype.ext (Prod.ext (ContinuousLinearMap.ext fun x => ?_) ?_))
      · change V'.obj.act (g * h) (p.1.1 (V.obj.act (g * h)⁻¹ x)) =
          V'.obj.act g (V'.obj.act h (p.1.1 (V.obj.act h⁻¹ (V.obj.act g⁻¹ x))))
        simp only [mul_inv_rev, map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply]
      · change V'.obj.act (g * h) p.1.2 = V'.obj.act g (V'.obj.act h p.1.2)
        simp only [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply]

end GThomCat

def GIsoCat.toGThomCat (𝒱 : Set (GInnerProductSpace.{w, v} G)) : GIsoCat 𝒱 ⥤ GThomCat 𝒱 where
  obj V := ⟨V.obj, V.mem⟩
  map f := OnePoint.some ⟨((f : _ ≃ₗᵢ[ℝ] _).toLinearIsometry.toContinuousLinearMap, 0),
    (f : _ ≃ₗᵢ[ℝ] _).norm_map, fun _ => inner_zero_right _⟩
  map_id _ :=
    congrArg OnePoint.some (Subtype.ext (Prod.ext (ContinuousLinearMap.ext fun _ => rfl) rfl))
  map_comp _ _ := congrArg OnePoint.some (Subtype.ext (Prod.ext
    (ContinuousLinearMap.ext fun _ => rfl) ((add_zero _).trans (map_zero _)).symm))


open MonoidalCategory

namespace GInnerProductSpace

structure OrthSum (𝒱 : Set (GInnerProductSpace.{w, v} G)) (V W : GInnerProductSpace.{w, v} G) where
  obj : GInnerProductSpace.{w, v} G
  mem : obj ∈ 𝒱
  inl : V →ₗᵢ[ℝ] obj
  inr : W →ₗᵢ[ℝ] obj
  inl_isEquivariant : IsEquivariant V obj inl
  inr_isEquivariant : IsEquivariant W obj inr
  isOrthSum : inl.IsOrthSum inr

structure ZeroMember (𝒱 : Set (GInnerProductSpace.{w, v} G)) where
  obj : GInnerProductSpace.{w, v} G
  mem : obj ∈ 𝒱
  finrank_eq_zero : Module.finrank ℝ obj = 0

end GInnerProductSpace

namespace CoordinateFree.GUniverse.CofinalSubcollection

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {𝒰 : GUniverse G U}
  (𝒲 : 𝒰.CofinalSubcollection.{w, u, v})

def chosenSum (V W : GIsoCat 𝒲.carrier) : GInnerProductSpace.OrthSum 𝒲.carrier V.obj W.obj :=
  Classical.choice <|
    let ⟨X, hX, i, j, hi, hj, ho, hr⟩ := 𝒲.exists_sum V.obj V.mem W.obj W.mem
    ⟨⟨X, hX, i, j, hi, hj, ⟨ho, hr⟩⟩⟩

abbrev sum (V W : GIsoCat 𝒲.carrier) : GIsoCat 𝒲.carrier :=
  ⟨(𝒲.chosenSum V W).obj, (𝒲.chosenSum V W).mem⟩

abbrev inl (V W : GIsoCat 𝒲.carrier) : V.obj →ₗᵢ[ℝ] (𝒲.sum V W).obj := (𝒲.chosenSum V W).inl

abbrev inr (V W : GIsoCat 𝒲.carrier) : W.obj →ₗᵢ[ℝ] (𝒲.sum V W).obj := (𝒲.chosenSum V W).inr

def chosenZero : GInnerProductSpace.ZeroMember 𝒲.carrier :=
  Classical.choice <| let ⟨Z, hZ, h⟩ := 𝒲.exists_zero; ⟨⟨Z, hZ, h⟩⟩

abbrev zero : GIsoCat 𝒲.carrier := ⟨𝒲.chosenZero.obj, 𝒲.chosenZero.mem⟩

end CoordinateFree.GUniverse.CofinalSubcollection

namespace GIsoCat

open CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {𝒰 : GUniverse G U}
  {𝒲 : 𝒰.CofinalSubcollection.{w, u, v}}

def isoOfEquiv {𝒱 : Set (GInnerProductSpace.{w, v} G)} {A B : GIsoCat 𝒱}
    (e : A.obj ≃ₗᵢ[ℝ] B.obj) : A ≅ B :=
  ⟨e, e.symm, e.self_trans_symm, e.symm_trans_self⟩

variable {A A' B B' C : GIsoCat 𝒲.carrier}

def tensorEquiv (f : A.obj ≃ₗᵢ[ℝ] A'.obj) (g : B.obj ≃ₗᵢ[ℝ] B'.obj) :
    (𝒲.sum A B).obj ≃ₗᵢ[ℝ] (𝒲.sum A' B').obj :=
  (𝒲.chosenSum A B).isOrthSum.equiv ((𝒲.chosenSum A' B').isOrthSum.comp_equiv f g)

def zeroIsometry (A : GIsoCat 𝒲.carrier) : 𝒲.zero.obj →ₗᵢ[ℝ] A.obj :=
  haveI := Module.finrank_zero_iff.1 𝒲.chosenZero.finrank_eq_zero
  { toLinearMap := 0
    norm_map' := fun z => by simp only [Subsingleton.elim z 0, LinearMap.zero_apply, norm_zero] }

def leftUnitorEquiv (A : GIsoCat 𝒲.carrier) : (𝒲.sum 𝒲.zero A).obj ≃ₗᵢ[ℝ] A.obj :=
  haveI := Module.finrank_zero_iff.1 𝒲.chosenZero.finrank_eq_zero
  (𝒲.chosenSum 𝒲.zero A).isOrthSum.equiv (.of_subsingleton (zeroIsometry A))

def rightUnitorEquiv (A : GIsoCat 𝒲.carrier) : (𝒲.sum A 𝒲.zero).obj ≃ₗᵢ[ℝ] A.obj :=
  haveI := Module.finrank_zero_iff.1 𝒲.chosenZero.finrank_eq_zero
  (𝒲.chosenSum A 𝒲.zero).isOrthSum.equiv
    (LinearIsometry.IsOrthSum.of_subsingleton (zeroIsometry A)).symm

def assocEquiv (A B C : GIsoCat 𝒲.carrier) :
    (𝒲.sum (𝒲.sum A B) C).obj ≃ₗᵢ[ℝ] (𝒲.sum A (𝒲.sum B C)).obj :=
  (𝒲.chosenSum (𝒲.sum A B) C).isOrthSum.equiv ((𝒲.chosenSum A B).isOrthSum.assoc
    (𝒲.chosenSum B C).isOrthSum (𝒲.chosenSum A (𝒲.sum B C)).isOrthSum)

def assocInvEquiv (A B C : GIsoCat 𝒲.carrier) :
    (𝒲.sum A (𝒲.sum B C)).obj ≃ₗᵢ[ℝ] (𝒲.sum (𝒲.sum A B) C).obj :=
  (𝒲.chosenSum A (𝒲.sum B C)).isOrthSum.equiv ((𝒲.chosenSum A B).isOrthSum.assoc'
    (𝒲.chosenSum B C).isOrthSum (𝒲.chosenSum (𝒲.sum A B) C).isOrthSum)

def assocIso (A B C : GIsoCat 𝒲.carrier) : 𝒲.sum (𝒲.sum A B) C ≅ 𝒲.sum A (𝒲.sum B C) where
  hom := assocEquiv A B C
  inv := assocInvEquiv A B C
  hom_inv_id := hom_ext <| by
    repeat' (
      intro x
      induction x using ((𝒲.chosenSum _ _).isOrthSum).induction
      case add x y hx hy => simp only [map_add, hx, hy]
      all_goals (
        (try simp only [CategoryStruct.comp, CategoryStruct.id, LinearIsometryEquiv.coe_trans,
          Function.comp_apply, LinearIsometryEquiv.coe_refl, id_eq, LinearIsometry.coe_comp,
          LinearIsometry.IsOrthSum.equiv_inl, LinearIsometry.IsOrthSum.equiv_inr,
          LinearIsometry.IsOrthSum.isometry_inl, LinearIsometry.IsOrthSum.isometry_inr, assocEquiv,
          assocInvEquiv])
        try (rename_i x; revert x)))
  inv_hom_id := hom_ext <| by
    repeat' (
      intro x
      induction x using ((𝒲.chosenSum _ _).isOrthSum).induction
      case add x y hx hy => simp only [map_add, hx, hy]
      all_goals (
        (try simp only [CategoryStruct.comp, CategoryStruct.id, LinearIsometryEquiv.coe_trans,
          Function.comp_apply, LinearIsometryEquiv.coe_refl, id_eq, LinearIsometry.coe_comp,
          LinearIsometry.IsOrthSum.equiv_inl, LinearIsometry.IsOrthSum.equiv_inr,
          LinearIsometry.IsOrthSum.isometry_inl, LinearIsometry.IsOrthSum.isometry_inr, assocEquiv,
          assocInvEquiv])
        try (rename_i x; revert x)))

def braidingEquiv (A B : GIsoCat 𝒲.carrier) : (𝒲.sum A B).obj ≃ₗᵢ[ℝ] (𝒲.sum B A).obj :=
  (𝒲.chosenSum A B).isOrthSum.equiv (𝒲.chosenSum B A).isOrthSum.symm

variable (𝒲) in
@[instance_reducible] def monoidalCategory : MonoidalCategory (GIsoCat 𝒲.carrier) where
  tensorObj := 𝒲.sum
  whiskerLeft X _ _ g := tensorEquiv (LinearIsometryEquiv.refl ℝ X.obj) g
  whiskerRight f Y := tensorEquiv f (LinearIsometryEquiv.refl ℝ Y.obj)
  tensorHom f g := tensorEquiv f g
  tensorUnit := 𝒲.zero
  associator := assocIso
  leftUnitor A := isoOfEquiv (leftUnitorEquiv A)
  rightUnitor A := isoOfEquiv (rightUnitorEquiv A)
  tensorHom_def _ _ := hom_ext <| by
    intro x
    induction x using ((𝒲.chosenSum _ _).isOrthSum).induction
    case add x y hx hy => simp only [map_add, hx, hy]
    all_goals simp only [CategoryStruct.comp, LinearIsometryEquiv.coe_trans, Function.comp_apply,
      LinearIsometryEquiv.coe_refl, id_eq, LinearIsometry.coe_comp,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometry.IsOrthSum.equiv_inl,
      LinearIsometry.IsOrthSum.equiv_inr, GIsoCat.toLinearIsometry_apply, tensorEquiv]
  id_tensorHom_id _ _ := hom_ext <| by
    intro x
    induction x using ((𝒲.chosenSum _ _).isOrthSum).induction
    case add x y hx hy => simp only [map_add, hx, hy]
    all_goals simp only [CategoryStruct.id, Function.comp_apply, LinearIsometryEquiv.coe_refl,
      id_eq, LinearIsometry.coe_comp, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometry.IsOrthSum.equiv_inl, LinearIsometry.IsOrthSum.equiv_inr, tensorEquiv]
  tensorHom_comp_tensorHom _ _ _ _ := hom_ext <| by
    intro x
    induction x using ((𝒲.chosenSum _ _).isOrthSum).induction
    case add x y hx hy => simp only [map_add, hx, hy]
    all_goals simp only [CategoryStruct.comp, LinearIsometryEquiv.coe_trans, Function.comp_apply,
      id_eq, LinearIsometry.coe_comp, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometry.IsOrthSum.equiv_inl, LinearIsometry.IsOrthSum.equiv_inr, GIsoCat.trans_apply,
      GIsoCat.toLinearIsometry_apply, tensorEquiv]
  whiskerLeft_id _ _ := hom_ext <| by
    intro x
    induction x using ((𝒲.chosenSum _ _).isOrthSum).induction
    case add x y hx hy => simp only [map_add, hx, hy]
    all_goals simp only [CategoryStruct.id, Function.comp_apply, LinearIsometryEquiv.coe_refl,
      id_eq, LinearIsometry.coe_comp, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometry.IsOrthSum.equiv_inl, LinearIsometry.IsOrthSum.equiv_inr, tensorEquiv]
  id_whiskerRight _ _ := hom_ext <| by
    intro x
    induction x using ((𝒲.chosenSum _ _).isOrthSum).induction
    case add x y hx hy => simp only [map_add, hx, hy]
    all_goals simp only [CategoryStruct.id, Function.comp_apply, LinearIsometryEquiv.coe_refl,
      id_eq, LinearIsometry.coe_comp, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometry.IsOrthSum.equiv_inl, LinearIsometry.IsOrthSum.equiv_inr, tensorEquiv]
  associator_naturality _ _ _ := hom_ext <| by
    repeat' (
      intro x
      induction x using ((𝒲.chosenSum _ _).isOrthSum).induction
      case add x y hx hy => simp only [map_add, hx, hy]
      all_goals (
        (try simp only [CategoryStruct.comp, LinearIsometryEquiv.coe_trans, Function.comp_apply,
          id_eq, LinearIsometry.coe_comp, LinearIsometryEquiv.coe_toLinearIsometry,
          LinearIsometry.IsOrthSum.equiv_inl, LinearIsometry.IsOrthSum.equiv_inr,
          LinearIsometry.IsOrthSum.isometry_inl, LinearIsometry.IsOrthSum.isometry_inr,
          GIsoCat.toLinearIsometry_apply, tensorEquiv, assocIso, assocEquiv])
        try (rename_i x; revert x)))
  leftUnitor_naturality _ := hom_ext <| by
    intro x
    induction x using ((𝒲.chosenSum _ _).isOrthSum).induction
    case add x y hx hy => simp only [map_add, hx, hy]
    all_goals simp only [CategoryStruct.comp, LinearIsometryEquiv.coe_trans, Function.comp_apply,
      LinearIsometryEquiv.coe_refl, id_eq, LinearIsometry.coe_comp, LinearIsometry.id_apply,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometry.IsOrthSum.equiv_inl,
      LinearIsometry.IsOrthSum.equiv_inr, GIsoCat.equiv_trans_apply, GIsoCat.toLinearIsometry_apply,
      GIsoCat.apply_zero, tensorEquiv, isoOfEquiv, leftUnitorEquiv, zeroIsometry,
      LinearIsometry.coe_mk, LinearMap.zero_apply]
  rightUnitor_naturality _ := hom_ext <| by
    intro x
    induction x using ((𝒲.chosenSum _ _).isOrthSum).induction
    case add x y hx hy => simp only [map_add, hx, hy]
    all_goals simp only [CategoryStruct.comp, LinearIsometryEquiv.coe_trans, Function.comp_apply,
      LinearIsometryEquiv.coe_refl, id_eq, LinearIsometry.coe_comp, LinearIsometry.id_apply,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometry.IsOrthSum.equiv_inl,
      LinearIsometry.IsOrthSum.equiv_inr, GIsoCat.equiv_trans_apply, GIsoCat.toLinearIsometry_apply,
      GIsoCat.apply_zero, tensorEquiv, isoOfEquiv, rightUnitorEquiv, zeroIsometry,
      LinearIsometry.coe_mk, LinearMap.zero_apply]
  pentagon _ _ _ _ := hom_ext <| by
    repeat' (
      intro x
      induction x using ((𝒲.chosenSum _ _).isOrthSum).induction
      case add x y hx hy => simp only [map_add, hx, hy]
      all_goals (
        (try simp only [CategoryStruct.comp, LinearIsometryEquiv.coe_trans, Function.comp_apply,
          LinearIsometryEquiv.coe_refl, id_eq, LinearIsometry.coe_comp,
          LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometry.IsOrthSum.equiv_inl,
          LinearIsometry.IsOrthSum.equiv_inr, LinearIsometry.IsOrthSum.isometry_inl,
          LinearIsometry.IsOrthSum.isometry_inr, tensorEquiv, assocIso, assocEquiv])
        try (rename_i x; revert x)))
  triangle _ _ := hom_ext <| by
    repeat' (
      intro x
      induction x using ((𝒲.chosenSum _ _).isOrthSum).induction
      case add x y hx hy => simp only [map_add, hx, hy]
      all_goals (
        (try simp only [CategoryStruct.comp, LinearIsometryEquiv.coe_trans, Function.comp_apply,
          LinearIsometryEquiv.coe_refl, id_eq, LinearIsometry.coe_comp, LinearIsometry.id_apply,
          LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometry.IsOrthSum.equiv_inl,
          LinearIsometry.IsOrthSum.equiv_inr, LinearIsometry.IsOrthSum.isometry_inl,
          LinearIsometry.IsOrthSum.isometry_inr, map_zero, tensorEquiv, assocIso, assocEquiv,
          isoOfEquiv, leftUnitorEquiv, rightUnitorEquiv, zeroIsometry, LinearIsometry.coe_mk,
          LinearMap.zero_apply])
        try (rename_i x; revert x)))

variable (𝒲) in
/-- The **symmetric monoidal structure of `I_G^W`** under direct sum of `G`-inner product spaces,
for a cofinal subcollection `W`: the product of two objects is an orthogonal sum of them in `W`,
and the symmetry exchanges the summands.

See more: mandell-may-equivariant-orthogonal p.36
Convention: the structure is carried by the underlying category, for a chosen sum of each pair (unique up to a unique equivariant isometry); it is one of the topological `G`-category, as the sum of arrows is continuous and commutes with conjugation and the structure maps are equivariant. -/
@[instance_reducible] def symmetricCategory :
    letI := monoidalCategory 𝒲
    SymmetricCategory (GIsoCat 𝒲.carrier) :=
  letI := monoidalCategory 𝒲
  { braiding A B := isoOfEquiv (braidingEquiv A B)
    braiding_naturality_right _ _ _ _ := hom_ext <| by
      intro x
      induction x using ((𝒲.chosenSum _ _).isOrthSum).induction
      case add x y hx hy => simp only [map_add, hx, hy]
      all_goals simp only [CategoryStruct.comp, MonoidalCategoryStruct.whiskerLeft,
        MonoidalCategoryStruct.whiskerRight, LinearIsometryEquiv.coe_trans, Function.comp_apply,
        LinearIsometryEquiv.coe_refl, id_eq, LinearIsometry.coe_comp,
        LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometry.IsOrthSum.equiv_inl,
        LinearIsometry.IsOrthSum.equiv_inr, GIsoCat.toLinearIsometry_apply, tensorEquiv, isoOfEquiv,
        braidingEquiv]
    braiding_naturality_left _ _ := hom_ext <| by
      intro x
      induction x using ((𝒲.chosenSum _ _).isOrthSum).induction
      case add x y hx hy => simp only [map_add, hx, hy]
      all_goals simp only [CategoryStruct.comp, MonoidalCategoryStruct.whiskerLeft,
        MonoidalCategoryStruct.whiskerRight, LinearIsometryEquiv.coe_trans, Function.comp_apply,
        LinearIsometryEquiv.coe_refl, id_eq, LinearIsometry.coe_comp,
        LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometry.IsOrthSum.equiv_inl,
        LinearIsometry.IsOrthSum.equiv_inr, GIsoCat.toLinearIsometry_apply, tensorEquiv, isoOfEquiv,
        braidingEquiv]
    hexagon_forward A B C :=
      show (assocEquiv A B C).trans ((braidingEquiv A (𝒲.sum B C)).trans (assocEquiv B C A)) =
        (tensorEquiv (braidingEquiv A B) (LinearIsometryEquiv.refl ℝ C.obj)).trans
          ((assocEquiv B A C).trans
            (tensorEquiv (LinearIsometryEquiv.refl ℝ B.obj) (braidingEquiv A C))) from
      LinearIsometryEquiv.ext <| by
        repeat' (
          intro x
          induction x using ((𝒲.chosenSum _ _).isOrthSum).induction
          case add x y hx hy => simp only [map_add, hx, hy]
          all_goals (
            (try simp only [LinearIsometryEquiv.coe_trans, Function.comp_apply,
              LinearIsometryEquiv.coe_refl, id_eq, LinearIsometry.coe_comp,
              LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometry.IsOrthSum.equiv_inl,
              LinearIsometry.IsOrthSum.equiv_inr, LinearIsometry.IsOrthSum.isometry_inl,
              LinearIsometry.IsOrthSum.isometry_inr, tensorEquiv, braidingEquiv, assocEquiv])
            try (rename_i x; revert x)))
    hexagon_reverse A B C :=
      show (assocInvEquiv A B C).trans
          ((braidingEquiv (𝒲.sum A B) C).trans (assocInvEquiv C A B)) =
        (tensorEquiv (LinearIsometryEquiv.refl ℝ A.obj) (braidingEquiv B C)).trans
          ((assocInvEquiv A C B).trans
            (tensorEquiv (braidingEquiv A C) (LinearIsometryEquiv.refl ℝ B.obj))) from
      LinearIsometryEquiv.ext <| by
        repeat' (
          intro x
          induction x using ((𝒲.chosenSum _ _).isOrthSum).induction
          case add x y hx hy => simp only [map_add, hx, hy]
          all_goals (
            (try simp only [LinearIsometryEquiv.coe_trans, Function.comp_apply,
              LinearIsometryEquiv.coe_refl, id_eq, LinearIsometry.coe_comp,
              LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometry.IsOrthSum.equiv_inl,
              LinearIsometry.IsOrthSum.equiv_inr, LinearIsometry.IsOrthSum.isometry_inl,
              LinearIsometry.IsOrthSum.isometry_inr, tensorEquiv, braidingEquiv, assocInvEquiv])
            try (rename_i x; revert x)))
    symmetry _ _ := hom_ext <| by
      intro x
      induction x using ((𝒲.chosenSum _ _).isOrthSum).induction
      case add x y hx hy => simp only [map_add, hx, hy]
      all_goals simp only [CategoryStruct.comp, CategoryStruct.id, LinearIsometryEquiv.coe_trans,
        Function.comp_apply, LinearIsometryEquiv.coe_refl, id_eq,
        LinearIsometry.IsOrthSum.equiv_inl, LinearIsometry.IsOrthSum.equiv_inr, isoOfEquiv,
        braidingEquiv] }

end GIsoCat

namespace GThomCat

open CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {𝒰 : GUniverse G U}
  {𝒲 : 𝒰.CofinalSubcollection.{w, u, v}}

abbrev toGIsoCat {𝒱 : Set (GInnerProductSpace.{w, v} G)} (V : GThomCat 𝒱) : GIsoCat 𝒱 :=
  ⟨V.obj, V.mem⟩

def ofEquiv {𝒱 : Set (GInnerProductSpace.{w, v} G)} {V W : GThomCat 𝒱}
    (e : V.obj ≃ₗᵢ[ℝ] W.obj) : V ⟶ W :=
  OnePoint.some ⟨(e.toLinearIsometry.toContinuousLinearMap, 0), e.norm_map,
    fun _ => inner_zero_right _⟩

def isoOfEquiv {𝒱 : Set (GInnerProductSpace.{w, v} G)} {V W : GThomCat 𝒱}
    (e : V.obj ≃ₗᵢ[ℝ] W.obj) : V ≅ W :=
  (GIsoCat.toGThomCat 𝒱).mapIso (GIsoCat.isoOfEquiv (A := V.toGIsoCat) (B := W.toGIsoCat) e)

variable (𝒲) in
abbrev sum (V W : GThomCat 𝒲.carrier) : GThomCat 𝒲.carrier :=
  ⟨(𝒲.sum V.toGIsoCat W.toGIsoCat).obj, (𝒲.sum V.toGIsoCat W.toGIsoCat).mem⟩

def isometry {E F : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (p : OrthogonalComplementBundle E F) : E →ₗᵢ[ℝ] F :=
  { toLinearMap := p.1.1.toLinearMap, norm_map' := p.2.1 }

variable {V V' W W' : GThomCat 𝒲.carrier} {A A' B B' : GIsoCat 𝒲.carrier}

def tensorIsometry (p : OrthogonalComplementBundle A.obj A'.obj)
    (q : OrthogonalComplementBundle B.obj B'.obj) : (𝒲.sum A B).obj →ₗᵢ[ℝ] (𝒲.sum A' B').obj :=
  (𝒲.chosenSum A B).isOrthSum.isometry ((𝒲.inl A' B').comp (isometry p))
    ((𝒲.inr A' B').comp (isometry q)) fun a b =>
      id ((𝒲.chosenSum A' B').isOrthSum.inner_eq_zero (isometry p a) (isometry q b))

def tensorBundle (p : OrthogonalComplementBundle A.obj A'.obj)
    (q : OrthogonalComplementBundle B.obj B'.obj) :
    OrthogonalComplementBundle (𝒲.sum A B).obj (𝒲.sum A' B').obj :=
  ⟨((tensorIsometry p q).toContinuousLinearMap, 𝒲.inl A' B' p.1.2 + 𝒲.inr A' B' q.1.2),
    (tensorIsometry p q).norm_map, fun y => by
      induction y using (𝒲.chosenSum A B).isOrthSum.induction with
      | inl a =>
        simp only [LinearIsometry.coe_toContinuousLinearMap, tensorIsometry,
          LinearIsometry.IsOrthSum.isometry_inl, LinearIsometry.coe_comp, Function.comp_apply,
          inner_add_right, LinearIsometry.inner_map_map,
          (𝒲.chosenSum A' B').isOrthSum.inner_eq_zero, add_zero]
        exact p.2.2 a
      | inr b =>
        simp only [LinearIsometry.coe_toContinuousLinearMap, tensorIsometry,
          LinearIsometry.IsOrthSum.isometry_inr, LinearIsometry.coe_comp, Function.comp_apply,
          inner_add_right, LinearIsometry.inner_map_map,
          (𝒲.chosenSum A' B').isOrthSum.symm.inner_eq_zero, zero_add]
        exact q.2.2 b
      | add y z hy hz => rw [map_add, inner_add_left, hy, hz, add_zero]⟩

def tensorHom : (V ⟶ V') → (W ⟶ W') → (sum 𝒲 V W ⟶ sum 𝒲 V' W')
  | OnePoint.some p, OnePoint.some q => OnePoint.some
    (tensorBundle (A := V.toGIsoCat) (A' := V'.toGIsoCat) (B := W.toGIsoCat)
      (B' := W'.toGIsoCat) p q)
  | _, _ => OnePoint.infty

variable (𝒲) in
abbrev unit : GThomCat 𝒲.carrier := ⟨𝒲.zero.obj, 𝒲.zero.mem⟩

def associator (V W X : GThomCat 𝒲.carrier) : sum 𝒲 (sum 𝒲 V W) X ≅ sum 𝒲 V (sum 𝒲 W X) :=
  (GIsoCat.toGThomCat 𝒲.carrier).mapIso (GIsoCat.assocIso V.toGIsoCat W.toGIsoCat X.toGIsoCat)

def leftUnitor (V : GThomCat 𝒲.carrier) : sum 𝒲 (unit 𝒲) V ≅ V :=
  isoOfEquiv (GIsoCat.leftUnitorEquiv V.toGIsoCat)

def rightUnitor (V : GThomCat 𝒲.carrier) : sum 𝒲 V (unit 𝒲) ≅ V :=
  isoOfEquiv (GIsoCat.rightUnitorEquiv V.toGIsoCat)

def braiding (V W : GThomCat 𝒲.carrier) : sum 𝒲 V W ≅ sum 𝒲 W V :=
  isoOfEquiv (GIsoCat.braidingEquiv V.toGIsoCat W.toGIsoCat)

variable (𝒲) in
@[instance_reducible] def monoidalCategory : MonoidalCategory (GThomCat 𝒲.carrier) where
  tensorObj := sum 𝒲
  whiskerLeft V _ _ q := tensorHom (𝟙 V) q
  whiskerRight p W := tensorHom p (𝟙 W)
  tensorHom := tensorHom
  tensorUnit := unit 𝒲
  associator := associator
  leftUnitor := leftUnitor
  rightUnitor := rightUnitor
  tensorHom_def p q := by
    induction p using OnePoint.rec <;> induction q using OnePoint.rec
    all_goals first | rfl | (
      refine congrArg OnePoint.some (Subtype.ext (Prod.ext (ContinuousLinearMap.ext ?_) ?_))
      · intro x
        induction x using ((𝒲.chosenSum _ _).isOrthSum).induction
        case add x y hx hy => simp only [map_add, hx, hy]
        all_goals simp only [Function.comp_apply, id_eq, LinearIsometry.coe_comp,
          LinearIsometry.IsOrthSum.isometry_inl, LinearIsometry.IsOrthSum.isometry_inr, map_zero,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_id',
          LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.coe_mk,
          ContinuousLinearMap.coe_coe, add_zero, zero_add, tensorBundle, tensorIsometry, isometry]
      · (try simp only [ContinuousLinearMap.coe_id', id_eq,
         LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.coe_mk,
         ContinuousLinearMap.coe_coe, LinearIsometry.coe_comp, Function.comp_apply,
         LinearIsometry.IsOrthSum.isometry_inl, add_zero, zero_add, map_zero, tensorBundle,
         tensorIsometry, isometry]); try abel)
  id_tensorHom_id _ _ := by
    refine congrArg OnePoint.some (Subtype.ext (Prod.ext (ContinuousLinearMap.ext ?_) ?_))
    · intro x
      induction x using ((𝒲.chosenSum _ _).isOrthSum).induction
      case add x y hx hy => simp only [map_add, hx, hy]
      all_goals simp only [Function.comp_apply, id_eq, LinearIsometry.coe_comp,
        LinearIsometry.IsOrthSum.isometry_inl, LinearIsometry.IsOrthSum.isometry_inr, map_zero,
        ContinuousLinearMap.coe_id', LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometry.coe_mk, ContinuousLinearMap.coe_coe, add_zero, tensorBundle, tensorIsometry,
        isometry]
    · (try simp only [add_zero, map_zero, tensorBundle, tensorIsometry, isometry]); try abel
  tensorHom_comp_tensorHom p q p' q' := by
    induction p using OnePoint.rec <;> induction q using OnePoint.rec <;>
      induction p' using OnePoint.rec <;> induction q' using OnePoint.rec
    all_goals first | rfl | (
      refine congrArg OnePoint.some (Subtype.ext (Prod.ext (ContinuousLinearMap.ext ?_) ?_))
      · intro x
        induction x using ((𝒲.chosenSum _ _).isOrthSum).induction
        case add x y hx hy => simp only [map_add, hx, hy]
        all_goals simp only [Function.comp_apply, LinearIsometry.coe_comp,
          LinearIsometry.IsOrthSum.isometry_inl, LinearIsometry.IsOrthSum.isometry_inr, map_add,
          ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
          LinearIsometry.coe_mk, ContinuousLinearMap.coe_coe, tensorBundle, tensorIsometry,
          isometry]
      · (try simp only [LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.coe_mk,
         ContinuousLinearMap.coe_coe, LinearIsometry.coe_comp, Function.comp_apply,
         LinearIsometry.IsOrthSum.isometry_inl, LinearIsometry.IsOrthSum.isometry_inr, map_add,
         tensorBundle, tensorIsometry, isometry]); try abel)
  whiskerLeft_id _ _ := by
    refine congrArg OnePoint.some (Subtype.ext (Prod.ext (ContinuousLinearMap.ext ?_) ?_))
    · intro x
      induction x using ((𝒲.chosenSum _ _).isOrthSum).induction
      case add x y hx hy => simp only [map_add, hx, hy]
      all_goals simp only [Function.comp_apply, id_eq, LinearIsometry.coe_comp,
        LinearIsometry.IsOrthSum.isometry_inl, LinearIsometry.IsOrthSum.isometry_inr, map_zero,
        ContinuousLinearMap.coe_id', LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometry.coe_mk, ContinuousLinearMap.coe_coe, add_zero, tensorBundle, tensorIsometry,
        isometry]
    · (try simp only [add_zero, map_zero, tensorBundle, tensorIsometry, isometry]); try abel
  id_whiskerRight _ _ := by
    refine congrArg OnePoint.some (Subtype.ext (Prod.ext (ContinuousLinearMap.ext ?_) ?_))
    · intro x
      induction x using ((𝒲.chosenSum _ _).isOrthSum).induction
      case add x y hx hy => simp only [map_add, hx, hy]
      all_goals simp only [Function.comp_apply, id_eq, LinearIsometry.coe_comp,
        LinearIsometry.IsOrthSum.isometry_inl, LinearIsometry.IsOrthSum.isometry_inr, map_zero,
        ContinuousLinearMap.coe_id', LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometry.coe_mk, ContinuousLinearMap.coe_coe, add_zero, tensorBundle, tensorIsometry,
        isometry]
    · (try simp only [add_zero, map_zero, tensorBundle, tensorIsometry, isometry]); try abel
  associator_naturality p q r := by
    induction p using OnePoint.rec <;> induction q using OnePoint.rec <;>
      induction r using OnePoint.rec
    all_goals first | rfl | (
      refine congrArg OnePoint.some (Subtype.ext (Prod.ext (ContinuousLinearMap.ext ?_) ?_))
      · repeat' (
          intro x
          induction x using ((𝒲.chosenSum _ _).isOrthSum).induction
          case add x y hx hy => simp only [map_add, hx, hy]
          all_goals (
            (try simp only [Function.comp_apply, LinearIsometry.coe_comp,
              LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometry.IsOrthSum.equiv_inl,
              LinearIsometry.IsOrthSum.equiv_inr, LinearIsometry.IsOrthSum.isometry_inl,
              LinearIsometry.IsOrthSum.isometry_inr, map_add, ContinuousLinearMap.comp_apply,
              LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.coe_mk,
              ContinuousLinearMap.coe_coe, tensorBundle, tensorIsometry, isometry, GIsoCat.assocIso,
              GIsoCat.assocEquiv])
            try (rename_i x; revert x)))
      · (try simp only [LinearIsometry.coe_toContinuousLinearMap,
         LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometry.coe_comp, Function.comp_apply,
         LinearIsometry.IsOrthSum.equiv_inl, LinearIsometry.IsOrthSum.equiv_inr,
         LinearIsometry.IsOrthSum.isometry_inl, LinearIsometry.IsOrthSum.isometry_inr, add_zero,
         zero_add, map_add, map_zero, tensorBundle, tensorIsometry, isometry, GIsoCat.assocIso,
         GIsoCat.assocEquiv]); try abel)
  leftUnitor_naturality p := by
    induction p using OnePoint.rec
    all_goals first | rfl | (
      refine congrArg OnePoint.some (Subtype.ext (Prod.ext (ContinuousLinearMap.ext ?_) ?_))
      · intro x
        induction x using ((𝒲.chosenSum _ _).isOrthSum).induction
        case add x y hx hy => simp only [map_add, hx, hy]
        all_goals simp only [Function.comp_apply, id_eq, LinearIsometry.coe_comp,
          LinearIsometry.id_apply, LinearIsometryEquiv.coe_toLinearIsometry,
          LinearIsometry.IsOrthSum.equiv_inl, LinearIsometry.IsOrthSum.equiv_inr,
          LinearIsometry.IsOrthSum.isometry_inl, LinearIsometry.IsOrthSum.isometry_inr, map_zero,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_id',
          LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.coe_mk,
          ContinuousLinearMap.coe_coe, zero_add, tensorBundle, tensorIsometry, isometry,
          GIsoCat.isoOfEquiv, GIsoCat.leftUnitorEquiv, GIsoCat.zeroIsometry, LinearMap.zero_apply]
      · (try simp only [LinearIsometry.coe_toContinuousLinearMap,
         LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometry.IsOrthSum.equiv_inr, add_zero,
         zero_add, map_zero, tensorBundle, tensorIsometry, isometry, GIsoCat.isoOfEquiv,
         GIsoCat.leftUnitorEquiv, GIsoCat.zeroIsometry]); try abel)
  rightUnitor_naturality p := by
    induction p using OnePoint.rec
    all_goals first | rfl | (
      refine congrArg OnePoint.some (Subtype.ext (Prod.ext (ContinuousLinearMap.ext ?_) ?_))
      · intro x
        induction x using ((𝒲.chosenSum _ _).isOrthSum).induction
        case add x y hx hy => simp only [map_add, hx, hy]
        all_goals simp only [Function.comp_apply, id_eq, LinearIsometry.coe_comp,
          LinearIsometry.id_apply, LinearIsometryEquiv.coe_toLinearIsometry,
          LinearIsometry.IsOrthSum.equiv_inl, LinearIsometry.IsOrthSum.equiv_inr,
          LinearIsometry.IsOrthSum.isometry_inl, LinearIsometry.IsOrthSum.isometry_inr, map_zero,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_id',
          LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.coe_mk,
          ContinuousLinearMap.coe_coe, add_zero, tensorBundle, tensorIsometry, isometry,
          GIsoCat.isoOfEquiv, GIsoCat.rightUnitorEquiv, GIsoCat.zeroIsometry, LinearMap.zero_apply]
      · (try simp only [LinearIsometry.coe_toContinuousLinearMap,
         LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometry.IsOrthSum.equiv_inl, add_zero,
         zero_add, map_zero, tensorBundle, tensorIsometry, isometry, GIsoCat.isoOfEquiv,
         GIsoCat.rightUnitorEquiv, GIsoCat.zeroIsometry]); try abel)
  pentagon _ _ _ _ := by
    refine congrArg OnePoint.some (Subtype.ext (Prod.ext (ContinuousLinearMap.ext ?_) ?_))
    · repeat' (
        intro x
        induction x using ((𝒲.chosenSum _ _).isOrthSum).induction
        case add x y hx hy => simp only [map_add, hx, hy]
        all_goals (
          (try simp only [Function.comp_apply, id_eq, LinearIsometry.coe_comp,
            LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometry.IsOrthSum.equiv_inl,
            LinearIsometry.IsOrthSum.equiv_inr, LinearIsometry.IsOrthSum.isometry_inl,
            LinearIsometry.IsOrthSum.isometry_inr, map_zero, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.coe_id', LinearIsometry.coe_toContinuousLinearMap,
            LinearIsometry.coe_mk, ContinuousLinearMap.coe_coe, add_zero, tensorBundle,
            tensorIsometry, isometry, GIsoCat.assocIso, GIsoCat.assocEquiv])
          try (rename_i x; revert x)))
    · (try simp only [add_zero, map_zero, tensorBundle, tensorIsometry, isometry, GIsoCat.assocIso,
       GIsoCat.assocEquiv]); try abel
  triangle _ _ := by
    refine congrArg OnePoint.some (Subtype.ext (Prod.ext (ContinuousLinearMap.ext ?_) ?_))
    · repeat' (
        intro x
        induction x using ((𝒲.chosenSum _ _).isOrthSum).induction
        case add x y hx hy => simp only [map_add, hx, hy]
        all_goals (
          (try simp only [Function.comp_apply, id_eq, LinearIsometry.coe_comp,
            LinearIsometry.id_apply, LinearIsometryEquiv.coe_toLinearIsometry,
            LinearIsometry.IsOrthSum.equiv_inl, LinearIsometry.IsOrthSum.equiv_inr,
            LinearIsometry.IsOrthSum.isometry_inl, LinearIsometry.IsOrthSum.isometry_inr, map_zero,
            ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_id',
            LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.coe_mk,
            ContinuousLinearMap.coe_coe, add_zero, tensorBundle, tensorIsometry, isometry,
            GIsoCat.assocIso, GIsoCat.assocEquiv, GIsoCat.isoOfEquiv, GIsoCat.leftUnitorEquiv,
            GIsoCat.rightUnitorEquiv, GIsoCat.zeroIsometry, LinearMap.zero_apply])
          try (rename_i x; revert x)))
    · (try simp only [add_zero, map_zero, tensorBundle, tensorIsometry, isometry,
       GIsoCat.isoOfEquiv, GIsoCat.leftUnitorEquiv, GIsoCat.rightUnitorEquiv,
       GIsoCat.zeroIsometry]); try abel

variable (𝒲) in
@[instance_reducible] def symmetricCategory :
    letI := monoidalCategory 𝒲
    SymmetricCategory (GThomCat 𝒲.carrier) :=
  letI := monoidalCategory 𝒲
  { braiding := braiding
    braiding_naturality_right _ _ _ q := by
      induction q using OnePoint.rec
      all_goals first | rfl | (
        refine congrArg OnePoint.some (Subtype.ext (Prod.ext (ContinuousLinearMap.ext ?_) ?_))
        · intro x
          induction x using ((𝒲.chosenSum _ _).isOrthSum).induction
          case add x y hx hy => simp only [map_add, hx, hy]
          all_goals simp only [Function.comp_apply, id_eq, LinearIsometry.coe_comp,
            LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometry.IsOrthSum.equiv_inl,
            LinearIsometry.IsOrthSum.equiv_inr, LinearIsometry.IsOrthSum.isometry_inl,
            LinearIsometry.IsOrthSum.isometry_inr, map_zero, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.coe_id', LinearIsometry.coe_toContinuousLinearMap,
            LinearIsometry.coe_mk, ContinuousLinearMap.coe_coe, add_zero, zero_add, tensorBundle,
            tensorIsometry, isometry, GIsoCat.isoOfEquiv, GIsoCat.braidingEquiv]
        · (try simp only [LinearIsometry.coe_toContinuousLinearMap,
           LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometry.IsOrthSum.equiv_inr, add_zero,
           zero_add, map_zero, tensorBundle, tensorIsometry, isometry, GIsoCat.isoOfEquiv,
           GIsoCat.braidingEquiv]); try abel)
    braiding_naturality_left p _ := by
      induction p using OnePoint.rec
      all_goals first | rfl | (
        refine congrArg OnePoint.some (Subtype.ext (Prod.ext (ContinuousLinearMap.ext ?_) ?_))
        · intro x
          induction x using ((𝒲.chosenSum _ _).isOrthSum).induction
          case add x y hx hy => simp only [map_add, hx, hy]
          all_goals simp only [Function.comp_apply, id_eq, LinearIsometry.coe_comp,
            LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometry.IsOrthSum.equiv_inl,
            LinearIsometry.IsOrthSum.equiv_inr, LinearIsometry.IsOrthSum.isometry_inl,
            LinearIsometry.IsOrthSum.isometry_inr, map_zero, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.coe_id', LinearIsometry.coe_toContinuousLinearMap,
            LinearIsometry.coe_mk, ContinuousLinearMap.coe_coe, add_zero, zero_add, tensorBundle,
            tensorIsometry, isometry, GIsoCat.isoOfEquiv, GIsoCat.braidingEquiv]
        · (try simp only [LinearIsometry.coe_toContinuousLinearMap,
           LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometry.IsOrthSum.equiv_inl, add_zero,
           zero_add, map_zero, tensorBundle, tensorIsometry, isometry, GIsoCat.isoOfEquiv,
           GIsoCat.braidingEquiv]); try abel)
    hexagon_forward V W X :=
      show (associator V W X).hom ≫ (braiding V (sum 𝒲 W X)).hom ≫ (associator W X V).hom =
        tensorHom (braiding V W).hom (𝟙 X) ≫ (associator W V X).hom ≫
          tensorHom (𝟙 W) (braiding V X).hom by
      refine congrArg OnePoint.some (Subtype.ext (Prod.ext (ContinuousLinearMap.ext ?_) ?_))
      · repeat' (
          intro x
          induction x using ((𝒲.chosenSum _ _).isOrthSum).induction
          case add x y hx hy => simp only [map_add, hx, hy]
          all_goals (
            (try simp only [Function.comp_apply, id_eq, LinearIsometry.coe_comp,
              LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometry.IsOrthSum.equiv_inl,
              LinearIsometry.IsOrthSum.equiv_inr, LinearIsometry.IsOrthSum.isometry_inl,
              LinearIsometry.IsOrthSum.isometry_inr, map_zero, ContinuousLinearMap.comp_apply,
              ContinuousLinearMap.coe_id', LinearIsometry.coe_toContinuousLinearMap,
              LinearIsometry.coe_mk, ContinuousLinearMap.coe_coe, add_zero, tensorBundle,
              tensorIsometry, isometry, GIsoCat.isoOfEquiv, GIsoCat.braidingEquiv, GIsoCat.assocIso,
              GIsoCat.assocEquiv])
            try (rename_i x; revert x)))
      · (try simp only [add_zero, map_zero, tensorBundle, tensorIsometry, isometry,
         GIsoCat.isoOfEquiv, GIsoCat.braidingEquiv, GIsoCat.assocIso, GIsoCat.assocEquiv]); try abel
    hexagon_reverse V W X :=
      show (associator V W X).inv ≫ (braiding (sum 𝒲 V W) X).hom ≫ (associator X V W).inv =
        tensorHom (𝟙 V) (braiding W X).hom ≫ (associator V X W).inv ≫
          tensorHom (braiding V X).hom (𝟙 W) by
      refine congrArg OnePoint.some (Subtype.ext (Prod.ext (ContinuousLinearMap.ext ?_) ?_))
      · repeat' (
          intro x
          induction x using ((𝒲.chosenSum _ _).isOrthSum).induction
          case add x y hx hy => simp only [map_add, hx, hy]
          all_goals (
            (try simp only [Function.comp_apply, id_eq, LinearIsometry.coe_comp,
              LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometry.IsOrthSum.equiv_inl,
              LinearIsometry.IsOrthSum.equiv_inr, LinearIsometry.IsOrthSum.isometry_inl,
              LinearIsometry.IsOrthSum.isometry_inr, map_zero, ContinuousLinearMap.comp_apply,
              ContinuousLinearMap.coe_id', LinearIsometry.coe_toContinuousLinearMap,
              LinearIsometry.coe_mk, ContinuousLinearMap.coe_coe, add_zero, tensorBundle,
              tensorIsometry, isometry, GIsoCat.isoOfEquiv, GIsoCat.braidingEquiv, GIsoCat.assocIso,
              GIsoCat.assocInvEquiv])
            try (rename_i x; revert x)))
      · (try simp only [add_zero, map_zero, tensorBundle, tensorIsometry, isometry,
         GIsoCat.isoOfEquiv, GIsoCat.braidingEquiv, GIsoCat.assocIso,
         GIsoCat.assocInvEquiv]); try abel
    symmetry _ _ := by
      refine congrArg OnePoint.some (Subtype.ext (Prod.ext (ContinuousLinearMap.ext ?_) ?_))
      · intro x
        induction x using ((𝒲.chosenSum _ _).isOrthSum).induction
        case add x y hx hy => simp only [map_add, hx, hy]
        all_goals simp only [id_eq, LinearIsometryEquiv.coe_toLinearIsometry,
          LinearIsometry.IsOrthSum.equiv_inl, LinearIsometry.IsOrthSum.equiv_inr,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_id',
          LinearIsometry.coe_toContinuousLinearMap, GIsoCat.isoOfEquiv, GIsoCat.braidingEquiv]
      · (try simp only [add_zero, map_zero, GIsoCat.isoOfEquiv, GIsoCat.braidingEquiv]); try abel }

end GThomCat

namespace GIsoCat

open CoordinateFree GThomCat

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {𝒰 : GUniverse G U}

@[instance_reducible] def toGThomCatMonoidal (𝒲 : 𝒰.CofinalSubcollection.{w, u, v}) :
    letI := GIsoCat.monoidalCategory 𝒲
    letI := GThomCat.monoidalCategory 𝒲
    (toGThomCat 𝒲.carrier).Monoidal :=
  letI := GIsoCat.monoidalCategory 𝒲
  letI := GThomCat.monoidalCategory 𝒲
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso _ _ := Iso.refl _
      μIso_hom_natural_left _ _ := by
        have key {V V' W W' : GThomCat 𝒲.carrier} (e : V.obj ≃ₗᵢ[ℝ] V'.obj)
            (e' : W.obj ≃ₗᵢ[ℝ] W'.obj) : GThomCat.tensorHom (ofEquiv e) (ofEquiv e') =
              ofEquiv (V := sum 𝒲 V W) (W := sum 𝒲 V' W') (tensorEquiv (A := V.toGIsoCat)
                (A' := V'.toGIsoCat) (B := W.toGIsoCat) (B' := W'.toGIsoCat) e e') := by
          refine congrArg OnePoint.some (Subtype.ext (Prod.ext (ContinuousLinearMap.ext ?_) ?_))
          · intro x
            induction x using ((𝒲.chosenSum _ _).isOrthSum).induction
            case add x y hx hy => simp only [map_add, hx, hy]
            all_goals simp only [Function.comp_apply, LinearIsometry.coe_comp,
              LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometry.IsOrthSum.equiv_inl,
              LinearIsometry.IsOrthSum.equiv_inr, LinearIsometry.IsOrthSum.isometry_inl,
              LinearIsometry.IsOrthSum.isometry_inr, map_zero,
              LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.coe_mk,
              ContinuousLinearMap.coe_coe, add_zero, tensorEquiv, tensorBundle, tensorIsometry,
              isometry]
          · (try simp only [add_zero, map_zero, tensorBundle, tensorIsometry, isometry]); try abel
        erw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
        exact key _ (LinearIsometryEquiv.refl ℝ _)
      μIso_hom_natural_right _ _ := by
        have key {V V' W W' : GThomCat 𝒲.carrier} (e : V.obj ≃ₗᵢ[ℝ] V'.obj)
            (e' : W.obj ≃ₗᵢ[ℝ] W'.obj) : GThomCat.tensorHom (ofEquiv e) (ofEquiv e') =
              ofEquiv (V := sum 𝒲 V W) (W := sum 𝒲 V' W') (tensorEquiv (A := V.toGIsoCat)
                (A' := V'.toGIsoCat) (B := W.toGIsoCat) (B' := W'.toGIsoCat) e e') := by
          refine congrArg OnePoint.some (Subtype.ext (Prod.ext (ContinuousLinearMap.ext ?_) ?_))
          · intro x
            induction x using ((𝒲.chosenSum _ _).isOrthSum).induction
            case add x y hx hy => simp only [map_add, hx, hy]
            all_goals simp only [Function.comp_apply, LinearIsometry.coe_comp,
              LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometry.IsOrthSum.equiv_inl,
              LinearIsometry.IsOrthSum.equiv_inr, LinearIsometry.IsOrthSum.isometry_inl,
              LinearIsometry.IsOrthSum.isometry_inr, map_zero,
              LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.coe_mk,
              ContinuousLinearMap.coe_coe, add_zero, tensorEquiv, tensorBundle, tensorIsometry,
              isometry]
          · (try simp only [add_zero, map_zero, tensorBundle, tensorIsometry, isometry]); try abel
        erw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
        exact key (LinearIsometryEquiv.refl ℝ _) _
      associativity _ _ _ := by
        erw [Iso.refl_hom, Iso.refl_hom, MonoidalCategory.id_whiskerRight,
          MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.id_comp, Category.comp_id,
          Category.comp_id]
        rfl
      left_unitality _ := by
        erw [Iso.refl_hom, Iso.refl_hom, MonoidalCategory.id_whiskerRight, Category.id_comp,
          Category.id_comp]
        rfl
      right_unitality _ := by
        erw [Iso.refl_hom, Iso.refl_hom, MonoidalCategory.whiskerLeft_id, Category.id_comp,
          Category.id_comp]
        rfl }

@[instance_reducible] def toGThomCatBraided (𝒲 : 𝒰.CofinalSubcollection.{w, u, v}) :
    letI := GIsoCat.monoidalCategory 𝒲
    letI := GThomCat.monoidalCategory 𝒲
    letI := GIsoCat.symmetricCategory 𝒲
    letI := GThomCat.symmetricCategory 𝒲
    (toGThomCat 𝒲.carrier).Braided :=
  letI := GIsoCat.monoidalCategory 𝒲
  letI := GThomCat.monoidalCategory 𝒲
  letI := GIsoCat.symmetricCategory 𝒲
  letI := GThomCat.symmetricCategory 𝒲
  { toGThomCatMonoidal 𝒲 with
    braided _ _ := by
      change 𝟙 _ ≫ _ = _ ≫ 𝟙 _
      erw [Category.id_comp, Category.comp_id]
      rfl }

end GIsoCat
