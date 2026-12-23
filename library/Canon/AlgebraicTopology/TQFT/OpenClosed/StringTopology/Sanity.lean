import Canon.AlgebraicTopology.TQFT.OpenClosed.StringTopology
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Mathlib.Topology.Order.DenselyOrdered

open CategoryTheory Abelian MonoidalCategory Filter Topology Set Limits
open scoped Manifold ContDiff

noncomputable section

namespace StringTopologySanity

/-- The family `true ↦ ℤ`, `false ↦ ℤ/2` of `ℤ`-modules. -/
def fam : Bool → ModuleCat.{0} ℤ
  | true => ModuleCat.of ℤ ℤ
  | false => ModuleCat.of ℤ (ZMod 2)

/-- `ℤ` as an object of `B`. -/
def oZ : ExtCategory fam := true

/-- `ℤ/2` as an object of `B`. -/
def oZ2 : ExtCategory fam := false

/-- The short complex `ℤ →(2) ℤ → ℤ/2`. -/
abbrev twoSeq : ShortComplex (ModuleCat.{0} ℤ) :=
  ModuleCat.shortComplexOfCompEqZero ((2 : ℤ) • LinearMap.id)
    (Int.castAddHom (ZMod 2)).toIntLinearMap (by ext; simp; decide)

/-- `Ext¹_ℤ(ℤ/2, ℤ) ≠ 0` is a morphism of `B`: `Hom_B(ℤ/2, ℤ)` is nontrivial although
`Hom_ℤ(ℤ/2, ℤ) = 0`, so the morphisms of `B` are the whole of `Ext*`, not only `Ext⁰`. -/
theorem ext_hom_nontrivial :
    Nontrivial (oZ2 ⟶ oZ) := by
  have hS : twoSeq.ShortExact := ModuleCat.shortComplex_shortExact _
    (fun (y : ℤ) => by
      change ((y : ℤ) : ZMod 2) = 0 ↔ ∃ x : ℤ, (2 : ℤ) • x = y
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      constructor
      · rintro ⟨k, rfl⟩; exact ⟨k, by simp⟩
      · rintro ⟨k, rfl⟩; exact ⟨k, by simp⟩)
    (fun (a b : ℤ) h => by
      change (2 : ℤ) • a = (2 : ℤ) • b at h
      rw [smul_eq_mul, smul_eq_mul] at h; exact (show a = b by omega))
    (fun (z : ZMod 2) => by obtain ⟨y, rfl⟩ := ZMod.intCast_surjective z; exact ⟨y, rfl⟩)
  have hne : hS.extClass ≠ 0 := by
    intro h0
    obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁ hS _ (Ext.mk₀ (𝟙 twoSeq.X₁))
      (add_zero 1) (by rw [h0, Ext.zero_comp])
    rw [← Ext.mk₀_homEquiv₀_apply x₂, Ext.mk₀_comp_mk₀] at hx₂
    have h1 := congrArg (fun g => ModuleCat.Hom.hom g (1 : ℤ)) ((Ext.mk₀_bijective _ _).1 hx₂)
    have h3 : ModuleCat.Hom.hom (Ext.homEquiv₀ x₂) (2 : ℤ) =
        2 * ModuleCat.Hom.hom (Ext.homEquiv₀ x₂) (1 : ℤ) := by
      rw [← smul_eq_mul, ← LinearMap.map_smul, smul_eq_mul, mul_one]
    simp [h3] at h1; omega
  exact (show Nontrivial (GradedExt (fam oZ2) (fam oZ)) from
    ⟨⟨DirectSum.of (fun n => Ext (fam false) (fam true) n) 1 hS.extClass, 0,
      fun h => hne (DirectSum.of_injective 1 (h.trans (map_zero _).symm))⟩⟩)

/-- Test (`Y = X`): out of the free rank-one module (`H*(X)` over itself) `Ext^{>0}` vanishes, so
`O_{XZ}` is concentrated in degree `0`, where it is `Hom(H, H*(Z)) = H*(Z)`. -/
theorem ext_from_free_degree_zero (f : oZ ⟶ oZ2) (n : ℕ) :
    (show GradedExt (fam oZ) (fam oZ2) from f) (n + 1) = 0 := by
  have : Projective (fam oZ) := ModuleCat.projective_of_free (Module.Basis.singleton Unit ℤ)
  exact Ext.eq_zero_of_projective _

/-- Test (`Y = X`, degree-`0` half): out of the free rank-one module `F i = R` (`H*(X)` over
itself), `Hom_B(i, j) = Ext⁰(R, F j) = Hom(R, F j) = F j` as abelian groups. -/
theorem ext_from_free_addEquiv {R : Type} [CommRing R] {ι : Type} (F : ι → ModuleCat.{0} R)
    (i j : ι) (hi : F i = ModuleCat.of R R) :
    Nonempty ((ExtCategory.of F i ⟶ ExtCategory.of F j) ≃+ F j) := by
  suffices h : ∀ X : ModuleCat.{0} R, X = ModuleCat.of R R → Nonempty (GradedExt X (F j) ≃+ F j)
    from h _ hi
  rintro X rfl
  have : Projective (ModuleCat.of R R) :=
    ModuleCat.projective_of_free (Module.Basis.singleton Unit R)
  let e : GradedExt (ModuleCat.of R R) (F j) ≃+ Ext (ModuleCat.of R R) (F j) 0 :=
    { toFun := fun f => f 0
      invFun := DirectSum.of (fun n => Ext (ModuleCat.of R R) (F j) n) 0
      left_inv := fun f => by
        ext n
        cases n with
        | zero => exact DirectSum.of_eq_same _ _
        | succ n => exact (Ext.eq_zero_of_projective _).trans (Ext.eq_zero_of_projective _).symm
      right_inv := fun x => DirectSum.of_eq_same _ _
      map_add' := fun f g => DirectSum.add_apply f g 0 }
  exact ⟨e.trans (Ext.addEquiv₀.trans (ModuleCat.homAddEquiv.trans
    (LinearMap.ringLmapEquivSelf R R (F j)).toAddEquiv))⟩

open ClosedOrientedManifold in
/-- `M = pt`: `C*(L pt) = 𝟙`, and the constant theory is a string topology theory. -/
theorem stringTopology_point (C : OrientedBordismCategory.{0} 1) (S : DisjointUnionMonoidal C)
    (D : Type) [Category.{0} D] [MonoidalCategory D] [SymmetricCategory D] :
    Nonempty (StringTopologyOperations C S (𝟙_ D)) :=
  ⟨{ obj := fun _ => 𝟙_ D
     op := fun _ _ => 𝟙 _
     op_congr := fun _ _ _ _ _ => rfl
     op_gluing := fun _ _ _ _ _ _ _ => (Category.id_comp _).symm
     op_cylinder := fun _ _ _ => rfl
     objTensor := fun _ _ => (λ_ (𝟙_ D)).symm
     op_tensor := fun _ _ _ _ _ _ _ => by simp
     objEmpty := fun _ _ => Iso.refl _
     objCircle := fun _ _ => Iso.refl _
     op_twist := fun _ _ _ => by simp [← unitors_equal]
     op_associator := fun _ _ _ _ _ _ _ _ _ _ => by dsimp; monoidal
     op_leftUnitor := fun _ _ _ _ _ _ => by simp
     op_rightUnitor := fun _ _ _ _ _ _ => by simp [← unitors_equal] }⟩

open ClosedOrientedManifold in
/-- Gluing the identity cylinder onto a surface does not change its operation. -/
theorem op_cylinder_gluing {C : OrientedBordismCategory.{0} 1} {S : DisjointUnionMonoidal C}
    {D : Type} [Category.{0} D] [MonoidalCategory D] [SymmetricCategory D] {A : D}
    (Z : StringTopologyOperations C S A)
    {Y₀ Y₁ : ClosedOrientedManifold.{0} 1} (W₁ : Cobordism Y₀ Y₀) (W₂ : Cobordism Y₀ Y₁)
    (W : Cobordism Y₀ Y₁) (h₁ : W₁.IsNoncompact) (h₂ : W₂.IsNoncompact) (h : W.IsNoncompact)
    (hc : W₁.IsMappingCylinderFun id) (hg : W₁.IsGluing W₂ W) : Z.op W h = Z.op W₂ h₂ := by
  rw [Z.op_gluing W₁ W₂ W h₁ h₂ h hg, Z.op_cylinder W₁ h₁ hc, Category.id_comp]

/-- A sphere with an open cap removed is connected. -/
theorem isPreconnected_sphere_diff_cap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c : E} (hc : ‖c‖ = 1) {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    IsPreconnected {x : E | ‖x‖ = 1 ∧ r ≤ ‖x - c‖} := by
  have key (x : E) (hx : ‖x‖ = 1) : r ≤ ‖x - c‖ ↔ inner ℝ x c ≤ 1 - r ^ 2 / 2 := by
    rw [← sq_le_sq₀ hr.le (norm_nonneg _), norm_sub_sq_real, hx, hc]
    constructor <;> intro h <;> linarith
  refine isPreconnected_of_forall (-c) fun x ⟨hx, hxc⟩ => ?_
  rw [key x hx] at hxc
  -- the great circle from `x` to `-c`
  let g : ℝ → E := fun s => (1 - s) • x - s • c
  have hN (s : ℝ) : ‖g s‖ ^ 2 = (1 - s) ^ 2 + s ^ 2 - 2 * s * (1 - s) * inner ℝ x c := by
    simp only [g, norm_sub_sq_real, norm_smul, hx, hc, inner_smul_left, inner_smul_right,
      Real.norm_eq_abs, mul_one, sq_abs, conj_trivial]
    ring
  have hg (s : ℝ) : inner ℝ (g s) c = (1 - s) * inner ℝ x c - s := by
    simp [g, inner_sub_left, inner_smul_left, hc]
  have ha : -1 ≤ inner ℝ x c := by
    have := abs_real_inner_le_norm x c
    rw [hx, hc, one_mul] at this
    exact (abs_le.1 this).1
  generalize inner ℝ x c = a at *
  have hpos (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : 0 < ‖g s‖ := by
    refine (norm_nonneg _).lt_of_ne' fun h => ?_
    have := hN s
    rw [h] at this
    nlinarith [hs.1, hs.2, mul_nonneg hs.1 (sub_nonneg.2 hs.2), sq_nonneg (1 - 2 * s)]
  refine ⟨(fun s => ‖g s‖⁻¹ • g s) '' Icc 0 1, ?_, ⟨1, by simp, by simp [g, hc]⟩,
    ⟨0, by simp, by simp [g, hx]⟩, isPreconnected_Icc.image _ ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    have h1 : ‖‖g s‖⁻¹ • g s‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos s hs).ne']
    refine ⟨h1, (key _ h1).2 ?_⟩
    rw [inner_smul_left, hg, conj_trivial, inv_mul_le_iff₀ (hpos s hs)]
    by_cases h0 : (1 - s) * a - s ≤ 0
    · exact h0.trans (mul_nonneg (hpos s hs).le (by nlinarith))
    · push Not at h0
      have ha0 : 0 < a := by nlinarith [hs.1, hs.2]
      refine (abs_le_of_sq_le_sq' ?_ (by positivity : 0 ≤ ‖g s‖ * a)).2.trans
        (mul_le_mul_of_nonneg_left hxc (norm_nonneg _))
      rw [mul_pow, hN]
      nlinarith [mul_nonneg hs.1 (mul_nonneg (by nlinarith : 0 ≤ 1 - a ^ 2)
        (by nlinarith [hs.1] : 0 ≤ 2 * (1 - s) * a - s))]
  · refine ContinuousOn.smul (ContinuousOn.inv₀ (by fun_prop) fun s hs => (hpos s hs).ne')
      (by fun_prop)

open ClosedOrientedManifold in
/-- The unit, the disc from the empty manifold to the circle, is an operation. -/
theorem isNoncompact_of_isElementary_zero_one {Y₀ Y₁ : ClosedOrientedManifold.{0} 1}
    {W : Cobordism Y₀ Y₁} (h : W.IsElementary 0 1) : W.IsNoncompact := by
  obtain ⟨f, c, r, hf, hr, hr', hc, -, hrange, -, hout⟩ := h
  have h0 : EuclideanSpace.single (0 : Fin (1 + 2)) (0 : ℝ) = 0 := by ext; simp
  have hc1 : ‖c (.inr 0)‖ = 1 := by simpa [h0] using hc (.inr 0)
  have hA : range f = {x | ‖x‖ = 1 ∧ r ≤ ‖x - c (.inr 0)‖} := by
    rw [hrange]
    ext x
    simp [h0]
  have : PreconnectedSpace W.W := ⟨by
    rw [← hf.isEmbedding.isInducing.isPreconnected_image, image_univ, hA]
    exact isPreconnected_sphere_diff_cap hc1 hr (by linarith)⟩
  have h2 : r ≤ ‖-c (.inr 0) - c (.inr 0)‖ := by
    rw [show -c (.inr 0) - c (.inr 0) = -(2 : ℝ) • c (.inr 0) by module, norm_smul, hc1]
    norm_num
    linarith
  obtain ⟨x, hx, hxr⟩ := (isPreconnected_sphere (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
      (0 : EuclideanSpace ℝ (Fin (1 + 2))) 1).intermediate_value (f := fun x => ‖x - c (.inr 0)‖)
      (a := c (.inr 0)) (b := -c (.inr 0)) (by simpa) (by simpa) (by fun_prop)
      ⟨by simpa using hr.le, h2⟩
  have hx' : x ∈ range (f ∘ W.inclOut) := by
    rw [hout]
    exact ⟨0, hxr, by simpa [h0] using hx⟩
  obtain ⟨y, -⟩ := hx'
  exact fun z => ⟨y, by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ _⟩

open ClosedOrientedManifold in
/-- A nonempty surface without outgoing end is not an operation. -/
theorem not_isNoncompact_of_isEmpty_out {Y₀ Y₁ : ClosedOrientedManifold.{0} 1}
    {W : Cobordism Y₀ Y₁} [IsEmpty Y₁] [Nonempty W.W] : ¬ W.IsNoncompact := fun h =>
  let ⟨y, _⟩ := h (Classical.arbitrary W.W); isEmptyElim y

open ClosedOrientedManifold in
/-- The counit, the disc from the circle to the empty manifold, is not an operation. -/
theorem not_isNoncompact_of_isElementary_one_zero {Y₀ Y₁ : ClosedOrientedManifold.{0} 1}
    {W : Cobordism Y₀ Y₁} (h : W.IsElementary 1 0) : ¬ W.IsNoncompact := by
  obtain ⟨f, c, r, -, -, hr', hc, -, hrange, -, hout⟩ := h
  have : IsEmpty Y₁ := ⟨fun y => by
    have : f (W.inclOut y) ∈ range (f ∘ W.inclOut) := ⟨y, rfl⟩
    rw [hout] at this
    exact this.choose.elim0⟩
  have h0 : EuclideanSpace.single (0 : Fin (1 + 2)) (0 : ℝ) = 0 := by ext; simp
  have hc1 : ‖c (.inl 0)‖ = 1 := by simpa [h0] using hc (.inl 0)
  have hx : -c (.inl 0) ∈ range f := by
    rw [hrange]
    refine ⟨⟨0, by simpa [h0] using hc1⟩, ?_⟩
    rintro (β | β)
    · obtain rfl := Subsingleton.elim β 0
      rw [show -c (.inl 0) - c (.inl 0) = -(2 : ℝ) • c (.inl 0) by module, norm_smul, hc1]
      norm_num
      linarith
    · exact β.elim0
  obtain ⟨x, -⟩ := hx
  have : Nonempty W.W := ⟨x⟩
  exact not_isNoncompact_of_isEmpty_out

open ClosedOrientedManifold in
/-- Every connected surface with nonempty outgoing end is an operation: the pair of pants in both
directions, the cylinder. -/
theorem isNoncompact_of_preconnected {Y₀ Y₁ : ClosedOrientedManifold.{0} 1}
    (W : Cobordism Y₀ Y₁) [PreconnectedSpace W.W] [Nonempty Y₁] : W.IsNoncompact := fun x =>
  ⟨Classical.arbitrary Y₁, by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ _⟩

open ClosedOrientedManifold in
/-- Operations can be composed: gluing keeps the condition. -/
theorem isNoncompact_of_isGluing {Y₀ Y₁ Y₂ : ClosedOrientedManifold.{0} 1}
    {W₁ : Cobordism Y₀ Y₁} {W₂ : Cobordism Y₁ Y₂} {W : Cobordism Y₀ Y₂} (h : W₁.IsGluing W₂ W)
    (h₁ : W₁.IsNoncompact) (h₂ : W₂.IsNoncompact) : W.IsNoncompact := by
  obtain ⟨j₁, j₂, hj₁, -, -, hj₂, -, -, -, -, hcov, -, hmid, -, hout⟩ := h
  have key (x : W₂.W) : ∃ y, W.inclOut y ∈ connectedComponent (j₂ x) := by
    obtain ⟨y, hy⟩ := h₂ x
    exact ⟨y, congrFun hout y ▸ hj₂.continuous.image_connectedComponent_subset x ⟨_, hy, rfl⟩⟩
  intro x
  rcases (hcov ▸ mem_univ x : x ∈ range j₁ ∪ range j₂) with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · obtain ⟨y, hy⟩ := h₁ x
    have hy' := hj₁.continuous.image_connectedComponent_subset x ⟨_, hy, rfl⟩
    obtain ⟨z, hz⟩ := key (W₂.inclIn y)
    refine ⟨z, ?_⟩
    rwa [connectedComponent_eq hy', show j₁ (W₁.inclOut y) = j₂ (W₂.inclIn y) from congrFun hmid y]
  · exact key x

open ClosedOrientedManifold in
/-- Monoidality with the cylinder law: `op (W ⊔ (Y × [0, 1])) = op W ▷ Z(Y)` through `objTensor`. -/
theorem op_tensor_cylinder {C : OrientedBordismCategory.{0} 1} {S : DisjointUnionMonoidal C}
    {D : Type} [Category.{0} D] [MonoidalCategory D] [SymmetricCategory D] {A : D}
    (Z : StringTopologyOperations C S A)
    {Y₀ Y₁ Y : ClosedOrientedManifold.{0} 1} (W : Cobordism Y₀ Y₁) (W' : Cobordism Y Y)
    (V : Cobordism (S.monoidal.tensorObj Y₀ Y) (S.monoidal.tensorObj Y₁ Y))
    (hW : W.IsNoncompact) (hW' : W'.IsNoncompact) (hV : V.IsNoncompact)
    (hc : W'.IsMappingCylinderFun id)
    (hu : V.IsDisjointUnion W W' (S.inl _ _) (S.inr _ _) (S.inl _ _) (S.inr _ _)) :
    Z.op V hV = (Z.objTensor Y₀ Y).hom ≫ (Z.op W hW ▷ Z.obj Y) ≫ (Z.objTensor Y₁ Y).inv := by
  rw [Z.op_tensor W W' V hW hW' hV hu, Z.op_cylinder W' hW' hc, tensorHom_id]

open ClosedOrientedManifold in
/-- Symmetry: gluing the twist `T : Y ⊔ Y' → Y' ⊔ Y` before `W` precomposes `op W` with the braiding
of `D` through `objTensor` (fails if `op` on the twist is only required to be invertible). -/
theorem op_twist_gluing {C : OrientedBordismCategory.{0} 1} {S : DisjointUnionMonoidal C}
    {D : Type} [Category.{0} D] [MonoidalCategory D] [SymmetricCategory D] {A : D}
    (Z : StringTopologyOperations C S A) {Y Y' Y₁ : ClosedOrientedManifold.{0} 1}
    (T : Cobordism (S.monoidal.tensorObj Y Y') (S.monoidal.tensorObj Y' Y))
    (W : Cobordism (S.monoidal.tensorObj Y' Y) Y₁) (V : Cobordism (S.monoidal.tensorObj Y Y') Y₁)
    (hT : T.IsNoncompact) (hW : W.IsNoncompact) (hV : V.IsNoncompact) (ht : S.IsTwist T)
    (hg : T.IsGluing W V) :
    Z.op V hV = (Z.objTensor Y Y').hom ≫ (β_ _ _).hom ≫ (Z.objTensor Y' Y).inv ≫ Z.op W hW := by
  rw [Z.op_gluing T W V hT hW hV hg, Z.op_twist T hT ht, Category.assoc, Category.assoc]

/-- The empty space carries exactly one `G`-local system up to isomorphism. -/
theorem localSystem_empty (G : Type) [Group G] :
    Nonempty (LocalSystemModuli G Empty) ∧ Subsingleton (LocalSystemModuli G Empty) := by
  have hE : IsEmpty (FundamentalGroupoid Empty) := ⟨fun x => isEmptyElim x.as⟩
  let F : FundamentalGroupoid Empty ⥤ SingleObj G :=
    { obj := hE.elim
      map := fun {x} => hE.elim x
      map_id := fun x => hE.elim x
      map_comp := fun {x} => hE.elim x }
  refine ⟨⟨toSkeleton F⟩, ⟨fun a b => ?_⟩⟩
  change @Eq (Skeleton (FundamentalGroupoid Empty ⥤ SingleObj G)) a b
  rw [← toSkeleton_fromSkeleton_obj a, ← toSkeleton_fromSkeleton_obj b,
    toSkeleton_eq_toSkeleton_iff]
  exact ⟨NatIso.ofComponents (fun x => hE.elim x) (fun {x} => hE.elim x)⟩

/-- Local systems are counted up to natural isomorphism: on the contractible `[0, 1]` every
`G`-local system is trivial, so there is exactly one class (there are `|G|` bare functors
`Π₁([0, 1]) ⥤ BG` agreeing on objects, one per value on the path `0 → 1`). -/
theorem localSystem_unitInterval_subsingleton (G : Type) [Group G] :
    Subsingleton (LocalSystemModuli G unitInterval) := by
  have : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, unitInterval.zero_mem⟩
  obtain ⟨e⟩ := SimplyConnectedSpace.equiv_unit (X := unitInterval)
  have key : ∀ P : FundamentalGroupoid unitInterval ⥤ SingleObj G,
      P ≅ e.functor ⋙ e.inverse ⋙ P := fun P =>
    (Functor.leftUnitor P).symm ≪≫ Functor.isoWhiskerRight e.unitIso P ≪≫
      Functor.associator _ _ _
  have all : ∀ P Q : FundamentalGroupoid unitInterval ⥤ SingleObj G, Nonempty (P ≅ Q) :=
    fun P Q => ⟨key P ≪≫ Functor.isoWhiskerLeft e.functor
      (Discrete.natIso (F := e.inverse ⋙ P) (G := e.inverse ⋙ Q) fun _ => eqToIso rfl) ≪≫
        (key Q).symm⟩
  refine ⟨fun a b => ?_⟩
  change @Eq (Skeleton (FundamentalGroupoid unitInterval ⥤ SingleObj G)) a b
  rw [← toSkeleton_fromSkeleton_obj a, ← toSkeleton_fromSkeleton_obj b,
    toSkeleton_eq_toSkeleton_iff]
  exact all _ _

/-- The inclusion `(0, 1) → ℝ`. -/
abbrev ιI : Ioo (0 : ℝ) 1 → ℝ := Subtype.val

/-- The stratum `{0, 1}`. -/
def βI : Bool → ℝ
  | true => 1
  | false => 0

/-- The coordinate `x` has a limit at each end of `(0, 1)`. -/
theorem coord_mem : (ιI : Ioo (0 : ℝ) 1 → ℝ) ∈ limitSubalgebra ιI βI :=
  fun p => ⟨βI p, tendsto_comap⟩

/-- `R_l` of the coordinate `x` is the coordinate on the stratum: `0` at `0`, `1` at `1`. -/
theorem restriction_coord :
    restrictionAtStratum ⊤ ιI βI ⟨ιI, Algebra.mem_inf.2 ⟨Algebra.mem_top, coord_mem⟩⟩ = βI := by
  funext p
  have : NeBot (comap ιI (𝓝 (βI p))) := mem_closure_iff_comap_neBot.1 (by
    rw [closure_Ioo zero_ne_one]; cases p <;> simp [βI])
  exact tendsto_comap.limUnder_eq

/-- `1/x` has no limit at `0`, so it is not in `O_l`. -/
theorem inv_not_mem : (fun x : Ioo (0 : ℝ) 1 => (x : ℝ)⁻¹) ∉ limitSubalgebra ιI βI := by
  intro hf
  obtain ⟨c, hc⟩ := hf false
  have : NeBot (comap ιI (𝓝 (βI false))) := mem_closure_iff_comap_neBot.1 (by
    rw [closure_Ioo zero_ne_one]; simp [βI])
  have htop : Tendsto (fun x : Ioo (0 : ℝ) 1 => (x : ℝ)⁻¹) (comap ιI (𝓝 (βI false))) atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2
      ⟨tendsto_comap, Eventually.of_forall fun x => x.2.1⟩)
  exact not_tendsto_nhds_of_tendsto_atTop htop c hc

end StringTopologySanity
